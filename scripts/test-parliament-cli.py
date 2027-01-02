#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Black-box executable tests using isolated real filesystem directories."""
from pathlib import Path
import copy
import datetime
import json
import os
import selectors
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
EXE = ROOT / '.lake/build/bin/polyfun-parliament'


def run(*args, text='', success=True):
    result = subprocess.run([str(EXE), *map(str, args)], input=text,
                            text=True, capture_output=True, timeout=30)
    if (result.returncode == 0) != success:
        raise AssertionError(f'{args}: status={result.returncode}\n{result.stdout}\n{result.stderr}')
    return result


def command(tag, **fields):
    return json.dumps({tag: fields}, ensure_ascii=False)


def journal(directory):
    return json.loads((directory / 'journal.json').read_text())


def exported(directory, revision):
    return directory / 'exports' / f'rev-{revision}'


def stop_process(process):
    """Reap a child even when an assertion or timeout interrupts its test."""
    try:
        if process.poll() is None:
            process.kill()
        process.wait(timeout=5)
    finally:
        for stream in (process.stdin, process.stdout, process.stderr):
            if stream is not None:
                stream.close()


def wait_for_output(process, expected, timeout=10):
    """Wait for an output prefix without blocking on an unfinished line."""
    deadline = time.monotonic() + timeout
    output = b''
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ)
        while len(output) < len(expected):
            if not selector.select(max(0, deadline - time.monotonic())):
                raise TimeoutError(f'waiting for {expected!r}; received {output!r}')
            chunk = os.read(process.stdout.fileno(), 4096)
            if not chunk:
                raise AssertionError(f'child exited before {expected!r}; received {output!r}')
            output += chunk
    assert output.startswith(expected), output


# A child that never prints must fail promptly rather than hanging the CI job.
silent = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'],
                          stdout=subprocess.PIPE)
try:
    try:
        wait_for_output(silent, b'\n', timeout=0.05)
    except TimeoutError:
        pass
    else:
        raise AssertionError('silent child did not time out')
finally:
    stop_process(silent)


with tempfile.TemporaryDirectory(prefix='parliament-cli-') as temporary:
    root = Path(temporary)
    run('verify', ROOT / 'Examples/Parliament/Fixtures/draft/journal.json', ROOT / 'Examples/Parliament/Fixtures/draft')
    config = json.loads(run('example-config').stdout)
    config['metadata'].update(organization='Assembly α & β', title='Budget *review*\n# literal')
    config_path = root / 'config.json'
    config_path.write_text(json.dumps(config, ensure_ascii=False))
    # Initialization claims the directory exclusively, even when two processes race.
    raced = root / 'new-parent' / 'raced-meeting'
    competitors = []
    try:
        for _ in range(2):
            competitors.append(subprocess.Popen(
                [str(EXE), 'new', '--config', str(config_path), '--dir', str(raced) + '/'],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True))
        for process in competitors:
            process.communicate('', timeout=30)
        assert sorted(process.returncode for process in competitors) == [0, 1]
    finally:
        for process in competitors:
            stop_process(process)
    assert journal(raced)['inputs'] == []
    meeting = root / 'meeting'
    text = (ROOT / 'Examples/Parliament/Fixtures/meeting.input').read_text()
    result = run('new', '--config', config_path, '--dir', meeting, text=text)
    # The chair states the motion with no ruling, and the minutes have none.
    assert 'Ruling (allow, deny, cancel)' not in result.stdout
    saved = journal(meeting)
    assert len(saved['inputs']) == 16
    # Each input carries the time that the operator's `time` lines set.
    assert saved['inputs'][0]['time'] == '2026-01-15T19:00:00'
    assert saved['inputs'][-1]['time'] == '2026-01-15T19:12:00'
    assert 'Inputs take the time 2026-01-15T19:04:00' in result.stdout
    first_export = exported(meeting, 16)
    minutes = json.loads((first_export / 'minutes.json').read_text())
    assert minutes['status'] == 'draft-unapproved' and minutes['adjourned'] is False
    decisions = [e['action'] for e in minutes['entries'] if e['action']['kind'] == 'decided']
    assert len(decisions) == 1 and decisions[0]['adopted'] is True
    assert decisions[0]['question']['motion']['main']['text'] == ['fund', 'the', 'library']
    assert [e['time'] for e in minutes['entries']][-1] == '2026-01-15T19:12:00'
    assert not any(e['action']['kind'] == 'ruled' for e in minutes['entries'])
    md = (first_export / 'minutes.md').read_text()
    assert '## Meeting 0, 2026-01-15\n\nThe meeting was called to order at 19:00, ' in md
    assert ('At 19:12: Ben Okoro moved “fund the library” (question 0). '
            'The motion was adopted by counted vote (2 yes, 0 no).\n') in md
    assert 'The meeting had not adjourned when this draft was made.' in md
    assert md.endswith('## Unresolved business\n\nNone.\n')
    assert 'α \\& β' in md and '\\*review\\*\\n\\# literal' in md
    run('verify', meeting / 'journal.json', first_export)
    recreated = root / 'recreated'
    run('replay', meeting / 'journal.json', '--out', recreated)
    for filename in ['minutes.md', 'minutes.json']:
        assert (first_export / filename).read_bytes() == (exported(recreated, 16) / filename).read_bytes()

    # EOF exports an unfinished draft without adding an adjournment or any other command.
    before = (meeting / 'journal.json').read_bytes()
    run('resume', meeting)
    assert (meeting / 'journal.json').read_bytes() == before
    # More than two IO chunks execute without losing or repeating terminal interactions.
    resumed = run('resume', meeting, text='status\n' * 150 + 'quit\n')
    assert resumed.stdout.count('Meeting 0, revision 16; phase') == 150
    assert (meeting / 'journal.json').read_bytes() == before
    run('new', '--config', config_path, '--dir', meeting, success=False)
    assert (meeting / 'journal.json').read_bytes() == before

    # Invalid JSON, rejected commands, and stale judgment replies are not journal entries.
    invalid = '\n'.join(['{broken', command('unsupported', name='reconsider'),
        command('answerJudgment', actor=0, request=1, revision=999,
                answer={'allowed': True, 'reason': 'stale'}), 'quit']) + '\n'
    result = run('resume', meeting, text=invalid)
    assert 'Input error' in result.stdout and 'Rejected' in result.stdout
    assert 'Rejected: not possible: this procedure is outside the modeled subset' in result.stdout
    assert (meeting / 'journal.json').read_bytes() == before

    # A breached rule is named with its citation, and so is every further breach.
    breach = command('propose', actor=0, motion={'main': {'text': ['pave', 'the', 'road']}})
    result = run('resume', meeting, text=breach + '\nquit\n')
    assert ('Rejected: out of order: the presiding officer does not debate or make motions '
            'while presiding [chair-impartial, RONR 43:29]; also breached: floor-required'
            ) in result.stdout
    assert (meeting / 'journal.json').read_bytes() == before

    # Guided terminal actions (including structured motions) follow the same machine.
    guided = '\n'.join(['time 2026-01-15T19:30', 'requestFloor', '1', 'recognize', '0', '1',
                        'propose', '1', 'adjourn', 'second', '2', 'stateQuestion', '0',
                        'seekConsent', '0', 'closeConsent', '0', 'quit']) + '\n'
    run('resume', meeting, text=guided)
    assert len(journal(meeting)['inputs']) == 23
    closed = exported(meeting, 23)
    closed_data = json.loads((closed / 'minutes.json').read_text())
    assert closed_data['adjourned'] is True
    assert any(e['action'].get('method') == 'consent' for e in closed_data['entries'])
    run('verify', meeting / 'journal.json', closed)

    # A second meeting keeps prior minutes and records new meeting identifiers.
    next_calendar = copy.deepcopy(config['calendar'])
    next_calendar.update(nextRegular='2026-03-15', meeting=1, session=1)
    # The clock gives the date of the new meeting. An earlier time is refused first.
    restart = 'time 2026-01-15T19:29\n' + command('openMeeting', actor=0) + '\n'
    restart += 'time 2026-02-15T19:00\n'
    restart += 'convene someday\nconvene 2026-03-15\n'
    restart += command('attendance', actor=0, member=0, present=True) + '\n'
    restart += command('openMeeting', actor=0) + '\nquit\n'
    result = run('resume', meeting, text=restart)
    assert 'This is earlier than the last recorded time, 2026-01-15T19:30:00.' in result.stdout
    assert ('Rejected: not possible: the time of the input is not valid, or is earlier than '
            'the last recorded time') in result.stdout
    assert [i['time'] for i in journal(meeting)['inputs']][-3:] == ['2026-02-15T19:00:00'] * 3
    # `convene DATE` starts the next regular meeting, and DATE is the regular meeting after it.
    assert ("Input error: expected a date as YYYY-MM-DD, got 'someday'. Usage: convene [DATE]"
            in result.stdout)
    assert journal(meeting)['inputs'][-3]['command'] == {
        'nextMeeting': {'actor': 0, 'calendar': next_calendar, 'newSession': True}}
    later = exported(meeting, 26)
    assert {e['meeting'] for e in json.loads((later / 'minutes.json').read_text())['entries']} == {0, 1}
    run('verify', meeting / 'journal.json', later)

    # Both files, including the machine-readable one, must exactly match the journal.
    for filename in ['minutes.md', 'minutes.json']:
        path = later / filename
        original = path.read_bytes()
        path.write_bytes(original + b'altered')
        run('verify', meeting / 'journal.json', later, success=False)
        run('replay', meeting / 'journal.json', '--out', meeting, success=False)
        assert path.read_bytes() == original + b'altered'  # immutable export is not overwritten
        path.write_bytes(original)

    invalid_wire = root / 'invalid.json'
    unknown = journal(meeting)
    unknown['version'] = 99
    invalid_wire.write_text(json.dumps(unknown))
    assert 'unsupported journal version' in run('replay', invalid_wire, '--out', root/'bad',
                                               success=False).stderr
    illegal = journal(meeting)
    illegal['inputs'].append({'time': '2026-02-15T19:05:00',
                              'command': {'unsupported': {'name': 'reconsider'}}})
    invalid_wire.write_text(json.dumps(illegal))
    assert 'input 26' in run('replay', invalid_wire, '--out', root/'bad', success=False).stderr
    # A journal whose times run backwards does not replay.
    backwards = journal(meeting)
    backwards['inputs'][3]['time'] = '2026-01-15T18:59:59'
    invalid_wire.write_text(json.dumps(backwards))
    assert 'input 3' in run('replay', invalid_wire, '--out', root/'bad', success=False).stderr
    invalid_wire.write_text('{bad')
    run('replay', invalid_wire, '--out', root/'bad', success=False)
    assert not (root/'bad').exists()

    # A real filesystem write failure stops acceptance and leaves the old journal recoverable.
    before = (meeting / 'journal.json').read_bytes()
    (meeting / 'journal.json.pending').mkdir()
    result = run('resume', meeting, text=command('attendance', actor=0, member=1, present=True)+'\n',
                 success=False)
    assert 'Journal persistence failed' in result.stdout
    assert (meeting / 'journal.json').read_bytes() == before
    (meeting / 'journal.json.pending').rmdir()
    run('resume', meeting)

    # An incomplete export directory stays unpublished; retry can complete it after recovery.
    broken = root / 'broken-export'
    (broken / 'exports/.pending-26/minutes.md').mkdir(parents=True)
    run('replay', meeting/'journal.json', '--out', broken, success=False)
    assert not exported(broken, 26).exists()
    (broken / 'exports/.pending-26/minutes.md').rmdir()
    run('replay', meeting/'journal.json', '--out', broken)
    run('verify', meeting/'journal.json', exported(broken, 26))

    # The chair may still rule on a motion, and the ruling is in the minutes.
    prefix, state, rest = text.partition('state\n')
    assert state and rest
    ruled = root / 'ruled'
    ruling = 'judge\nallow\nWithin the assembly purpose.\nproceed\n'
    result = run('new', '--config', config_path, '--dir', ruled, text=prefix + ruling + state + rest)
    assert 'Ruling (allow, deny, cancel)' in result.stdout
    assert len(journal(ruled)['inputs']) == 18
    assert ('At 19:04, the chair ruled the motion in order (ruling 1, admissibility). '
            'Reason: Within the assembly purpose\\.\n'
            in (exported(ruled, 18) / 'minutes.md').read_text())
    run('verify', ruled / 'journal.json', exported(ruled, 18))

    # A counted vote is announced by its numbers, and a voice vote by its result.
    announced = root / 'announced'
    second_motion = [command('requestFloor', actor=2), command('recognize', actor=0, member=2),
                     command('propose', actor=2, motion={'main': {'text': ['pave', 'the', 'road']}}),
                     command('second', actor=3), command('stateQuestion', actor=0),
                     command('openVote', actor=0), command('declare', actor=0, adopted=False)]
    lines = [command('openVote', actor=0), command('count', actor=0, tally={'yes': 4, 'no': 1}),
             'count', '0', '2', '1'] + second_motion + ['quit']
    result = run('new', '--config', config_path, '--dir', announced,
                 text=prefix + state + '\n'.join(lines) + '\n')
    assert ('Rejected: not possible: the count has more votes than there are voting members '
            'present') in result.stdout
    assert len(journal(announced)['inputs']) == 21
    md = (exported(announced, 21) / 'minutes.md').read_text()
    assert '(question 0). The motion was adopted by counted vote (2 yes, 1 no).' in md
    assert '(question 2). The motion was lost by voice vote.' in md
    methods = [e['action']['method'] for e in
               json.loads((exported(announced, 21) / 'minutes.json').read_text())['entries']
               if e['action']['kind'] == 'decided']
    assert methods == [{'counted': {'tally': {'yes': 2, 'no': 1}}}, 'voice']
    run('verify', announced / 'journal.json', exported(announced, 21))

    # The shorthand names members by a word of their names, and reports what it cannot read.
    # A line of the shorthand and the JSON form of its command enter the same journal.
    spoken = root / 'spoken'
    lines = ['time 2026-01-15T19:00', 'help', 'here ada', 'here BEN', 'here cl', 'here 3',
             'here zed', 'here', 'floor ben extra', 'frobnicate', 'open', 'next', 'next',
             'move ada pave the road', '!', 'second ben', 'state', 'put', 'count 9 9',
             'count 3 1', 'quit']
    result = run('new', '--config', config_path, '--dir', spoken, text='\n'.join(lines) + '\n')
    assert '  move MEMBER WORDS: a main motion with this wording' in result.stdout
    assert '  count YES NO: the chair announces a counted vote' in result.stdout
    assert "Input error: no member is named 'zed'. Usage: here MEMBER" in result.stdout
    assert '  here MEMBER...: each member is present' in result.stdout
    assert 'Input error: this line needs a member. Usage: here MEMBER...' in result.stdout
    assert 'Input error: this line takes one member. Usage: floor MEMBER' in result.stdout
    assert "Input error: 'frobnicate' is not a verb of the shorthand" in result.stdout
    # The chair moves a motion. Recognition is implied, so the only breach is the chair's
    # part in the business, and `!` records the whole line with that breach.
    assert ('Rejected at `move ada pave the road`: out of order: the presiding officer does '
            'not debate or make motions while presiding [chair-impartial, RONR 43:29]. '
            'Enter `!` to record it as it happened. Nothing from this line was entered'
            ) in result.stdout
    assert ('Accepted revisions 8 to 10:\n  floor ada (implied)\n  recognize ada (implied)\n'
            '  move ada pave the road (out of order: chair-impartial [RONR 43:29])\n'
            ) in result.stdout
    assert ('Rejected: not possible: the count has more votes than there are voting members '
            'present') in result.stdout
    entered = [i['command'] for i in journal(spoken)['inputs']]
    assert entered[:4] == [{'attendance': {'actor': 0, 'member': m, 'present': True}}
                           for m in range(4)]
    assert entered[7:10] == [
        {'requestFloor': {'actor': 0}}, {'recognize': {'actor': 0, 'member': 0}},
        {'propose': {'actor': 0, 'motion': {'main': {'text': ['pave', 'the', 'road']}}}}]
    assert [i.get('override', False) for i in journal(spoken)['inputs']][7:10] == [
        False, False, True]
    assert entered[-1] == {'count': {'actor': 0, 'tally': {'yes': 3, 'no': 1}}}
    assert len(entered) == 14

    # A line implies the routine steps that put it in order, and is entered whole or not at
    # all. A verb that takes a member takes several.
    implied = root / 'implied'
    lines = ['time 2026-01-15T19:00', 'here ada ben cleo dev', 'open', 'next', 'next',
             'move ben fund the library', 'carried', 'second cleo', 'speak ben', 'speak dev',
             'yes ben cleo', 'no dev', 'result', 'move dev plant trees', 'second ben',
             'agreed', 'here ada zed', 'gone dev zed', 'yes ben',
             '{"propose":{"actor":2,"motion":{"main":{"text":["pave"]}}}}',
             'floor cleo', 'adjourned', 'recognize cleo', 'yield cleo',
             'time 2026-01-15T21:00', 'note', 'The treasurer reported a balance of $1,204.17.',
             'note   Guests   were present.',
             'time 2026-01-15T21:05', 'adjourned', 'adjourned', 'quit']
    result = run('new', '--config', config_path, '--dir', implied, text='\n'.join(lines) + '\n')
    assert 'Accepted revisions 1 to 4:\n  here ada\n  here ben\n  here cleo\n  here dev\n' in result.stdout
    assert ('Accepted revisions 8 to 10:\n  floor ben (implied)\n  recognize ben (implied)\n'
            '  move ben fund the library\n') in result.stdout
    assert ('Rejected at `state`, a step that the line implies: out of order: a motion needs '
            'a second before the chair states it [second-required, RONR 4:9-14]. '
            'Enter `!` to record it as it happened\n') in result.stdout
    assert ('Accepted revisions 12 to 15:\n  state (implied)\n  floor ben (implied)\n'
            '  recognize ben (implied)\n  speak ben\n') in result.stdout
    assert ('Accepted revisions 16 to 19:\n  yield ben (implied)\n  floor dev (implied)\n'
            '  recognize dev (implied)\n  speak dev\n') in result.stdout
    assert ('Accepted revisions 20 to 23:\n  yield dev (implied)\n  put (implied)\n'
            '  yes ben\n  yes cleo\n') in result.stdout
    assert ('Accepted revisions 30 to 32:\n  state (implied)\n  consent (implied)\n'
            '  agreed\n') in result.stdout
    assert "Input error: no member is named 'zed'. Usage: here MEMBER..." in result.stdout
    assert "Input error: no member is named 'zed'. Usage: gone MEMBER..." in result.stdout
    assert ('Rejected at `put`, a step that the line implies: not possible: '
            ) in result.stdout
    # A JSON command is entered exactly: the mover was not recognized, and nothing is implied.
    assert 'Rejected: out of order:' in result.stdout and '[floor-required, RONR 42:2]' in result.stdout
    names = [next(iter(i['command'])) for i in journal(implied)['inputs']]
    assert names == (['attendance'] * 4 + ['openMeeting', 'advanceBusiness', 'advanceBusiness']
                     + ['requestFloor', 'recognize', 'propose', 'second']
                     + ['stateQuestion', 'requestFloor', 'recognize', 'speak']
                     + ['yieldFloor', 'requestFloor', 'recognize', 'speak']
                     + ['yieldFloor', 'openVote', 'vote', 'vote', 'vote', 'announce']
                     + ['requestFloor', 'recognize', 'propose', 'second']
                     + ['stateQuestion', 'seekConsent', 'closeConsent']
                     + ['requestFloor', 'recognize', 'yieldFloor', 'note', 'note',
                        'declareAdjourned'])
    # `note` alone prompts for the text, and a line of shorthand gives it after the verb.
    assert [i['command'] for i in journal(implied)['inputs'][-3:-1]] == [
        {'note': {'text': 'The treasurer reported a balance of $1,204.17.'}},
        {'note': {'text': 'Guests were present.'}}]
    assert not any(i.get('override', False) for i in journal(implied)['inputs'])
    # The chair declares the meeting adjourned only when no member seeks the floor, and once.
    assert ('Rejected: out of order: the chair declares the meeting adjourned without a motion '
            'only when no business is pending and no member seeks the floor '
            '[further-business, RONR 21:15]. Enter `!` to record it as it happened'
            ) in result.stdout
    assert 'Rejected: not possible: ' in result.stdout
    md = (exported(implied, 38) / 'minutes.md').read_text()
    assert ('At 21:00: The treasurer reported a balance of \\$1,204\\.17\\.\n\n'
            'At 21:00: Guests were present\\.\n\nThe meeting adjourned at 21:05.\n') in md
    assert 'had not adjourned' not in md
    assert ('Ben Okoro moved “fund the library” (question 0). '
            'The motion was adopted by counted vote (2 yes, 1 no).') in md
    assert ('Dev Anand moved “plant trees” (question 2). '
            'The motion was adopted by unanimous consent.') in md
    run('verify', implied / 'journal.json', exported(implied, 38))

    # The garden club: two meetings from the transcripts that the manual quotes. The journal,
    # the minutes and the audit are the files of the fixture, byte for byte.
    club = ROOT / 'Examples/Parliament/Fixtures/garden-club'
    record = root / 'club'
    result = run('new', '--config', club / 'assembly.json', '--dir', record,
                 text=(club / 'january.input').read_text())
    assert 'Took back revisions 46 to 48:' in result.stdout
    assert ('Rejected at `move bo buy seeds`: out of order: business needs a quorum '
            '[quorum, RONR 40:6].') in result.stdout
    assert '  recess MEMBER TIME: bo, fay\n  adjourn MEMBER: bo, fay\n' in result.stdout
    assert '  move MEMBER WORDS' not in result.stdout.split('business needs a quorum')[1]
    assert result.stdout.rstrip().endswith('Published draft revision 61.')
    run('verify', record / 'journal.json', exported(record, 61))
    result = run('resume', record, text=(club / 'february.input').read_text())
    assert 'Rejected' not in result.stdout and 'Input error' not in result.stdout
    assert (record / 'journal.json').read_bytes() == (club / 'journal.json').read_bytes()
    for name in ['minutes.md', 'minutes.json']:
        assert (exported(record, 105) / name).read_bytes() == (club / name).read_bytes(), name
    assert run('audit', record / 'journal.json').stdout == (club / 'audit.txt').read_text()
    run('verify', club / 'journal.json', club)
    # `minutes` prints the draft of the whole journal, or of one meeting under the same head.
    whole = (club / 'minutes.md').read_text()
    assert run('minutes', club / 'journal.json').stdout == whole
    head, first, second = whole.split('## Meeting ')
    second = second.split('## Unresolved business')[0]
    # February approved the minutes of January as corrected. The head of the whole document
    # names both meetings, and the head of one meeting gives the status of that meeting.
    status = 'Minutes. Approved: meeting 0. Not approved: meeting 1.'
    assert status in head
    assert first.startswith('0, 2026-01-08\n\nThese minutes were approved as corrected on '
                            '2026-02-12.\n\n')
    assert ('the minutes of meeting 0 were approved as corrected: the treasurer reported a '
            'balance of \\$1,240\\.17\n') in second
    assert run('minutes', club / 'journal.json', '--meeting', 0).stdout == (
        head.replace(status, 'Minutes of meeting 0, approved on 2026-02-12.')
        + '## Meeting ' + first)
    assert run('minutes', club / 'journal.json', '--meeting', 1).stdout == (
        head.replace(status, 'Draft minutes, not approved.') + '## Meeting ' + second)
    # The minutes of a meeting are approved at a later meeting.
    result = run('new', '--config', club / 'assembly.json', '--dir', root / 'club-early',
                 text='here ana bo chen dee\nopen\napprove 0\n? approve 0\nquit\n')
    assert result.stdout.count('only the minutes of an earlier meeting are approved') == 2
    result = run('minutes', club / 'journal.json', '--meeting', 4, success=False)
    assert ('the journal records no action of meeting 4. It records meeting 0, 1'
            in result.stderr)
    assert 'expected the number of a meeting' in run(
        'minutes', club / 'journal.json', '--meeting', 'x', success=False).stderr
    minutes = json.loads((club / 'minutes.json').read_text())
    assert minutes['approvedMinutes'] == [0]
    assert {entry['meeting'] for entry in minutes['entries']} == {0, 1}
    assert minutes['adjourned'] is True and len(minutes['unresolved']) == 1

    # The roster is part of the record. A member is admitted by adding the member to the
    # stored roster, and the record replays under it. A member who has acted is not removed.
    grown = root / 'club-grown'
    grown.mkdir()
    stored = json.loads((club / 'journal.json').read_text())
    stored['config']['members'].append(
        {'id': 6, 'name': 'Gus Hale', 'votes': True, 'countsForQuorum': True})
    (grown / 'journal.json').write_text(json.dumps(stored, ensure_ascii=False))
    march = ['time 2026-03-12T19:00', 'convene 2026-04-09', 'here ana bo chen gus', 'open',
             'approve 1', 'next', 'move gus plant tulips by the gate', 'resume 15', 'carried',
             'next', 'move gus plant tulips by the gate', 'second bo', 'carried', 'adjourned',
             'quit']
    result = run('resume', grown, text='\n'.join(march) + '\n')
    # The question that was postponed to this meeting comes before new business.
    assert result.stdout.count('Rejected') == 1
    assert ('Rejected at `move gus plant tulips by the gate`: out of order: business comes up '
            'in its class, and business that is due comes first') in result.stdout
    printed = run('minutes', grown / 'journal.json', '--meeting', 2).stdout
    assert 'the minutes of meeting 1 were approved as read.' in printed
    assert 'Gus Hale moved “plant tulips by the gate”' in printed
    assert 'Dee Abara moved “order seeds from the co\\-op”' in printed
    shrunk = root / 'club-shrunk'
    shrunk.mkdir()
    stored['config']['members'] = [m for m in stored['config']['members'] if m['id'] != 4]
    (shrunk / 'journal.json').write_text(json.dumps(stored, ensure_ascii=False))
    assert 'no such member is on the roster' in run(
        'resume', shrunk, text='quit\n', success=False).stderr

    # An amendment names its place by words of the main motion. The journal stores numbers.
    phrase = root / 'phrase'
    lines = ['time 2026-01-15T19:00', 'here ada ben cleo dev', 'open', 'next', 'next',
             'move ben fund the library and the park', 'second cleo', 'strike dev the',
             'strike dev library insert museum', 'second ben', 'carried',
             'insert cleo new before the park', 'second ben', 'carried',
             'add dev by May', 'second ben', 'carried', 'quit']
    result = run('new', '--config', config_path, '--dir', phrase, text='\n'.join(lines) + '\n')
    assert ("Input error: 'the' occurs more than once in the motion. Enter the amendment with "
            '`amend` and the numbers of the words. Usage: strike MEMBER PHRASE [insert WORDS]'
            ) in result.stdout
    assert '  strike dev library insert museum\n' in result.stdout
    # The notice writes the insertion with the fewest words that name its place.
    assert '  insert cleo new after and\n' in result.stdout
    assert '  add dev by May\n' in result.stdout
    assert ('Question 0, version 3, moved by Ben Okoro: fund the museum and new the park by May'
            ) in result.stdout
    edits = [i['command']['propose']['motion']['primary']['edit']
             for i in journal(phrase)['inputs'] if 'primary' in str(i['command'])]
    assert edits == [{'start': 2, 'count': 1, 'words': ['museum']},
                     {'start': 4, 'count': 0, 'words': ['new']},
                     {'start': 7, 'count': 0, 'words': ['by', 'May']}]
    # The terminal and the minutes word each amendment by the motion that it amended.
    assert ('Question 2, version 0, moved by Dev Anand: Amend question 0 by striking out '
            '“library” and inserting “museum”\n') in result.stdout
    assert ('Proposed: Question 4, version 0, moved by Cleo Marsh: Amend question 0 by '
            'inserting “new” after “and”\n') in result.stdout
    draft = exported(phrase, len(journal(phrase)['inputs']))
    md = (draft / 'minutes.md').read_text()
    assert ('Dev Anand moved to amend question 0 by striking out “library” and inserting '
            '“museum” (question 2). The motion was adopted by voice vote.') in md
    assert 'Cleo Marsh moved to amend question 0 by inserting “new” after “and” (question 4).' in md
    assert 'Dev Anand moved to amend question 0 by adding “by May” (question 6).' in md
    entries = json.loads((draft / 'minutes.json').read_text())['entries']
    assert [e['amends'] for e in entries if 'amends' in e][0] == [
        'fund', 'the', 'library', 'and', 'the', 'park']
    assert sum('amends' in e for e in entries) == 3

    # `undo` takes back the last line of the session, with the steps that it implied. The
    # journal keeps what was taken back. The corrected line takes the same revisions.
    undo = root / 'undo'
    lines = ['undo', 'time 2026-01-15T19:00', 'here ada ben cleo dev', 'open', 'next', 'next',
             '?', 'move ben fund the libary', 'undo', 'move ben fund the library', '?',
             '? carried', '? yes cleo dev', '? {"second":{"actor":2}}', 'second cleo',
             '? yes cleo dev', '? frobnicate', 'undo 99', 'undo x', 'undo 0', 'quit']
    result = run('new', '--config', config_path, '--dir', undo, text='\n'.join(lines) + '\n')
    assert ('Input error: no line has been entered in this session that `undo` could take '
            'back. `undo N` takes back the last N recorded steps') in result.stdout
    assert ('Took back revisions 8 to 10:\n  floor ben\n  recognize ben\n'
            '  move ben fund the libary\n') in result.stdout
    assert 'The journal has 11 recorded steps, so 99 cannot be taken back.' in result.stdout
    assert 'Input error: expected a number of recorded steps. Usage: undo [N]' in result.stdout
    assert 'Nothing was taken back.' in result.stdout
    # `?` lists the lines that are in order, and `?` before a line records nothing.
    assert ('In order now:\n  here MEMBER...: every member\n  gone MEMBER...: every member\n'
            '  chair MEMBER: ben, cleo, dev\n  floor MEMBER: every member\n'
            '  recognize MEMBER: every member\n  move MEMBER WORDS: ben, cleo, dev\n'
            ) in result.stdout
    assert '  second MEMBER: cleo, dev\n  unseconded\n  withdraw MEMBER: ben\n' in result.stdout
    assert '`? LINE` says what a line would enter, or why it would be rejected.' in result.stdout
    assert ('Would be rejected at `state`, a step that the line implies: out of order: a motion '
            'needs a second before the chair states it [second-required, RONR 4:9-14]. '
            'Enter `!` to record it as it happened\n') in result.stdout
    assert 'In order. Nothing was recorded.\n' in result.stdout
    assert ('In order. Nothing was recorded. The line would enter:\n  state (implied)\n'
            '  put (implied)\n  yes cleo\n  yes dev\n') in result.stdout
    assert "Input error: 'frobnicate' is not a verb of the shorthand" in result.stdout
    stored = journal(undo)
    assert len(stored['inputs']) == 11
    assert stored['inputs'][9]['command']['propose']['motion'] == {
        'main': {'text': ['fund', 'the', 'library']}}
    assert [(step['revision'], step['text']) for step in stored['retracted']] == [
        (10, 'move ben fund the libary'), (9, 'recognize ben'), (8, 'floor ben')]
    first = exported(undo, 11)
    run('verify', undo / 'journal.json', first)
    # A later session takes back recorded steps by number. The draft of revision 11 was
    # published, so it is set aside under another name and is not deleted.
    lines = ['undo', 'undo 2', 'audit', 'move ben fund the museum', 'second dev', 'quit']
    result = run('resume', undo, text='\n'.join(lines) + '\n')
    assert 'no line has been entered in this session' in result.stdout
    assert ('Took back revisions 10 to 11:\n  move ben fund the library\n  second cleo\n'
            ) in result.stdout
    assert ('No recorded step breaches a rule of order.\n5 recorded steps were taken back:\n'
            'revision 10, 2026-01-15 19:00: move ben fund the libary\n') in result.stdout
    assert 'revision 11, 2026-01-15 19:00: second cleo\n' in result.stdout
    assert [i['command'] for i in journal(undo)['inputs'][9:]] == [
        {'propose': {'actor': 1, 'motion': {'main': {'text': ['fund', 'the', 'museum']}}}},
        {'second': {'actor': 3}}]
    assert len(journal(undo)['retracted']) == 5
    assert 'museum' in (exported(undo, 11) / 'minutes.md').read_text()
    run('verify', undo / 'journal.json', exported(undo, 11))
    # The draft that was set aside is what the journal said then, and is not what it says now.
    aside = undo / 'exports' / 'taken-back-rev-11'
    assert 'library' in (aside / 'minutes.md').read_text()
    run('verify', undo / 'journal.json', aside, success=False)
    # The audit of a stored journal lists what was taken back.
    result = run('audit', undo / 'journal.json')
    assert '5 recorded steps were taken back:' in result.stdout
    # Two members share a first name, so the first name alone names neither.
    twins = copy.deepcopy(config)
    twins['members'][1]['name'] = 'Ada Okoro'
    twins_path = root / 'twins.json'
    twins_path.write_text(json.dumps(twins, ensure_ascii=False))
    result = run('new', '--config', twins_path, '--dir', root / 'twins',
                 text='here ada\nhere okoro\nhere lindqvist\nquit\n')
    assert ("Input error: 'ada' names more than one member: Ada Lindqvist, Ada Okoro"
            in result.stdout)
    assert [i['command']['attendance']['member']
            for i in journal(root / 'twins')['inputs']] == [1, 0]

    # Cancelled/EOF judgment prompts never manufacture a ruling.
    cancelled = root / 'cancelled'
    run('new', '--config', config_path, '--dir', cancelled, text=prefix+'judge\ncancel\n')
    assert len(journal(cancelled)['inputs']) == 11
    assert not any('answerJudgment' in i['command'] for i in journal(cancelled)['inputs'])
    run('resume', cancelled, text='judge\n')
    assert len(journal(cancelled)['inputs']) == 11

    # Without a `time` line an input takes the time of this machine's clock.
    clocked = root / 'clocked'
    started = datetime.datetime.now().replace(microsecond=0)
    run('new', '--config', config_path, '--dir', clocked,
        text=command('attendance', actor=0, member=1, present=True) + '\nquit\n')
    stamp = datetime.datetime.fromisoformat(journal(clocked)['inputs'][0]['time'])
    assert started <= stamp <= datetime.datetime.now()

    # The presiding officer is absent. A member opens the meeting and another takes the chair.
    vacant = root / 'vacant'
    absent = '\n'.join(
        ['time 2026-01-15T19:00'] +
        [command('attendance', actor=1, member=m, present=True) for m in (1, 2, 3)] +
        [command('openMeeting', actor=0), command('openMeeting', actor=1),
         'preside', '1', '2', command('advanceBusiness', actor=2), 'quit']) + '\n'
    result = run('new', '--config', config_path, '--dir', vacant, text=absent)
    assert 'the chair is empty' in result.stdout and 'Cleo Marsh in the chair' in result.stdout
    assert ('Rejected: out of order: only the presiding officer does this '
            '[presiding-officer, RONR 47:7]') in result.stdout
    assert journal(vacant)['inputs'][4]['command'] == {'preside': {'actor': 1, 'member': 2}}
    md = (exported(vacant, 6) / 'minutes.md').read_text()
    assert ' by Ben Okoro, in the absence of the presiding officer.\n' in md
    assert ', Cleo Marsh took the chair.\n' in md
    run('verify', vacant / 'journal.json', exported(vacant, 6))

    # A command that is out of order is refused, and `!` records it as it happened.
    irregular = root / 'irregular'
    motion = command('propose', actor=0, motion={'main': {'text': ['pave', 'the', 'road']}})
    lines = (['time 2026-01-15T19:00', '!'] +
             [command('attendance', actor=0, member=m, present=True) for m in (0, 1, 2)] +
             [command('openMeeting', actor=0)] + [command('advanceBusiness', actor=0)] * 2 +
             [motion, '!', '!' + command('unsupported', name='reconsider'), 'audit', 'quit'])
    result = run('new', '--config', config_path, '--dir', irregular, text='\n'.join(lines) + '\n')
    assert 'Input error: no line has been entered that `!` could record' in result.stdout
    assert ('[chair-impartial, RONR 43:29]; also breached: floor-required. '
            'Enter `!` to record it as it happened') in result.stdout
    assert ('Recorded revision 7 out of order: chair-impartial [RONR 43:29], '
            'floor-required [RONR 42:2].') in result.stdout
    refusal = 'Rejected: not possible: this procedure is outside the modeled subset\n'
    assert refusal in result.stdout
    listing = ('2 recorded breaches of the rules of order:\n'
               'revision 7, 2026-01-15 19:00: chair-impartial: the presiding officer does not '
               'debate or make motions while presiding [RONR 43:29]\n'
               '  waived: unless a point of order was raised at the time [RONR 23:5]\n'
               'revision 7, 2026-01-15 19:00: floor-required: a member needs the floor to speak '
               'or to make a motion [RONR 42:2]\n'
               '  waived: unless a point of order was raised at the time [RONR 23:5]\n')
    assert listing in result.stdout
    assert [i.get('override') for i in journal(irregular)['inputs']] == [None] * 6 + [True]
    assert run('audit', irregular / 'journal.json').stdout == listing
    assert 'chair-impartial' not in (exported(irregular, 7) / 'minutes.md').read_text()
    run('verify', irregular / 'journal.json', exported(irregular, 7))
    assert (run('audit', meeting / 'journal.json').stdout ==
            'No recorded step breaches a rule of order.\n')
    # Without its override the recorded breach does not replay.
    strict = journal(irregular)
    del strict['inputs'][-1]['override']
    invalid_wire.write_text(json.dumps(strict))
    assert 'input 6' in run('audit', invalid_wire, success=False).stderr

    # An assembly takes optional rules out of force, and the same motion is then in order.
    def with_rules(name, *codes):
        path = root / f'{name}.json'
        relaxed = dict(config, rules=dict(config['rules'], notInForce=list(codes)))
        path.write_text(json.dumps(relaxed, ensure_ascii=False))
        return path

    board = root / 'board'
    board_config = with_rules('board-config', 'chair-impartial', 'floor-required')
    lines = (['time 2026-01-15T19:00'] +
             [command('attendance', actor=0, member=m, present=True) for m in (0, 1, 2)] +
             [command('openMeeting', actor=0)] + [command('advanceBusiness', actor=0)] * 2 +
             [motion, 'status', 'audit', 'quit'])
    result = run('new', '--config', board_config, '--dir', board, text='\n'.join(lines) + '\n')
    assert 'Accepted revision 7.' in result.stdout
    assert 'suspended bundles. Not in force: floor-required, chair-impartial.' in result.stdout
    assert 'No recorded step breaches a rule of order.' in result.stdout
    assert journal(board)['config']['rules']['notInForce'] == ['chair-impartial', 'floor-required']
    assert all('override' not in i for i in journal(board)['inputs'])
    run('verify', board / 'journal.json', exported(board, 7))
    # The journal of the board does not replay under rules that apply every rule.
    strict = journal(board)
    strict['config']['rules']['notInForce'] = []
    invalid_wire.write_text(json.dumps(strict))
    assert 'input 6' in run('audit', invalid_wire, success=False).stderr
    # Only an optional rule can be listed, and only by a name that exists.
    refused = run('new', '--config', with_rules('lawless', 'quorum'), '--dir', root / 'lawless',
                  success=False)
    assert "the rule 'quorum' is always in force and cannot be listed in notInForce" in refused.stderr
    refused = run('new', '--config', with_rules('unknown', 'no-such-rule'),
                  '--dir', root / 'unknown', success=False)
    assert "unknown rule of order 'no-such-rule'" in refused.stderr
    assert not (root / 'lawless').exists() and not (root / 'unknown').exists()

    # A lock covers the live writer even though the journal itself is replaced by rename.
    live = subprocess.Popen([str(EXE), 'resume', str(meeting)], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        # The newline header is emitted after acquiring the writer lock.
        wait_for_output(live, b'\n')
        blocked = run('resume', meeting, success=False)
        assert 'another writer' in blocked.stderr
        live.communicate(b'quit\n', timeout=10)
        assert live.returncode == 0
    finally:
        stop_process(live)

print('CLI: live judgments, guided commands, new/resume/replay/verify, exact exports, EOF, '
      'invalid input, multiple meetings, locks, and filesystem recovery passed.')
