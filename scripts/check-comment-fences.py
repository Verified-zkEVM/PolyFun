#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Keep a block comment at the left margin from hiding the declaration that follows it.

A declaration written after the `-/` of the comment that documents it parses, builds and
runs, and is invisible to a reader scanning the left margin for declarations. In the shape
a docstring reflow produces:

    the identity lens. -/ def hidden : Nat := 2

nothing else in the repository rejects that line.

Lean's own `linter.style.whitespace` rejects a command that does not start at the beginning
of a line, and this package turns it on through `weak.linter.mathlibStandardSet` in
`lakefile.toml`. It is silent on the *doc-comment* form of the shape above, and that is
positional rather than a property of the lakefile: a doc comment is part of the command it
documents, so the command *does* start at the beginning of a line — the line where the `/--`
opened, several lines earlier. The other forms it does catch.

So the shape divides by what a warning *does*, not by whether a linter exists:

* the `/--` form draws nothing anywhere, the libraries the elaboration linters run over
  included, because the linter's position for such a command is the `/--` at column 0 and
  there is nothing left to report. That holds for a wrapped `/--` and for a one-line `/--`,
  each before a `def` and before `@[simp] theorem` / `instance`. *This form is the one the
  gate alone covers.*
* the `/-` and `/-!` forms, wrapped or on one line, each draw a warning, as an indented
  `def` and a second `def` after a mid-line `/- … -/` do. In the production, example and
  case-study libraries that warning already fails CI, because `lake build … --wfail` (and
  `./scripts/validate.sh`) turn linter warnings into build failures. This gate is redundant
  there and deliberately says the same thing.
* `scripts/` sources elaborate no such warning, and every form of the shape survives in
  them: the fixture libraries this package builds under `scripts/` import nothing outside
  their own code, so `weak.linter.mathlibStandardSet` has nothing to register from and is
  silently dropped. A single Mathlib import in one fixture would flip that for that file.

The rule, in one sentence: *a block comment that begins its line must be the last thing on
the line where it ends.* The test is positional — where the comment opens, not what the text
after it turns out to be. A comment at column 0 is a top-level comment wherever the code
around it is indented, and code written after its `-/` is then a declaration that no longer
starts its own line. A comment that opens part-way into a line is untouched however many
lines it spans: it is an annotation inside an expression, a field, a constructor or a tactic
block, the code around it is on the line the reader is already reading, and it hides
nothing. Reaching those would cost innocent code — a wrapped field docstring, a `/--`
opening indented inside a `structure` or `class` body, is a common shape in this repository,
and a rule that also keyed on "spans more than one line" would put every one of them one
reflow away from failing CI, with a message telling the author to move a declaration off a
left margin it was never on.

Two things written after the `-/` hide nothing and are skipped: further complete `/- … -/`
comments, and a `--` comment running to the end of the line.

Rejected by design, and not a declaration: Lean also lets a term, a structure field, a
tactic or a list element begin at column 0, where the enclosing command's indentation has
run out, and a comment written in front of one of those is rejected like a top-level one. A
further shape is rejected for a different reason — a comment at column 0 whose line ends
inside a second, still-open comment, which the rule reports rather than guessing about what
the next line holds.

Interpolated strings, raw strings, character literals and `«…»` identifiers are handled by
the shared Lean comment scanner `scripts/lean_lexer.py`, which the writing checker also uses,
so a lexing fix reaches every checker that reads Lean source. Its recognition is lexical, not
Lean's extensible parser: custom interpolation syntax and argument-bearing message helpers
such as `throwErrorAt ref "..."` are not recognized, and comments in their interpolations are
outside this gate's coverage.

Scope: every Lean source the repository tracks or would track — tracked files plus untracked
ones that are not ignored. `--root DIR` checks the repository at `DIR` instead, so a project
that depends on PolyFun can run this checker on its own sources. A top-level `third_party/`
tree is vendored code and is excluded; PolyFun vendors none, but a repository checked with
`--root` may. `PolyFunFrontier/` is a nested package on its own toolchain, but its sources
are plain text to this gate and are scanned like any other.

What this cannot catch. The same-line `/--` form has an uncovered layout: a comment at the
left margin whose declaration is *indented on the next line*. The comment is the last thing
on its line, so the rule does not apply; and `linter.style.whitespace` measures the command
from the `/--` at column 0, so it draws no warning either. The remaining forms — an indented
comment followed by a declaration on its closing line, a single-line comment that starts
mid-line and is followed by a declaration, two declarations on one line with no comment, and
a declaration after the closing quote of a multi-line string literal — are reported by
`linter.style.whitespace` wherever it is registered, so they already fail the `--wfail`
builds. Widening to "nothing may ever follow `-/`" would cover the mid-line form and would
also reject the wrapped field docstrings above, which hide nothing — and would still not
reach the string form.

Usage:
    scripts/check-comment-fences.py            # every tracked/untracked Lean source
    scripts/check-comment-fences.py --root DIR # the same, in the repository at DIR
    scripts/check-comment-fences.py PATH...    # those files, or every .lean under them
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_lexer import comments, is_identifier_tail, skip_character_literal, skip_string  # noqa: E402

EXCLUDED_TOP_LEVEL = {"third_party"}
REPOSITORY_ROOT = Path(__file__).resolve().parent.parent


def block_comments(source: str) -> list[tuple[int, int, int, str]]:
    """Recognized block comments, as `(open line, open column, close line, text after `-/`)`.

    Line and column numbers are 1- and 0-based. `lean_lexer.comments` finds the comments.
    A comment left unterminated at end of file is reported as closing there, which is what
    Lean would report too.
    """
    result: list[tuple[int, int, int, str]] = []
    for comment in comments(source):
        if comment.kind != "block":
            continue
        newline = source.find("\n", comment.end)
        trailing = source[comment.end:len(source) if newline < 0 else newline]
        result.append((comment.open_line, comment.open_column, comment.close_line, trailing))
    return result


def hidden_code(trailing: str) -> str:
    """What is left of the text after a `-/` once the things that hide nothing are removed.

    Two of them: further complete `/- ... -/` comments, and a `--` comment running to the
    end of the line. So `/- a -/ /- b -/ def x` still reports `def x`, while `/- a -/ /- b
    -/` and `/- a -/ -- note` report nothing and are accepted. A block comment that opens
    here and does not close on this line is left in place: whatever follows it is on a later
    line, and the rule reports rather than guesses.
    """
    rest = trailing.strip()
    while rest.startswith("/-"):
        depth, cursor = 0, 0
        while cursor < len(rest):
            if rest.startswith("/-", cursor):
                depth += 1
                cursor += 2
            elif rest.startswith("-/", cursor):
                depth -= 1
                cursor += 2
                if depth == 0:
                    break
            else:
                cursor += 1
        if depth != 0:
            return rest
        rest = rest[cursor:].strip()
    return "" if rest.startswith("--") else rest


def quoted_code(text: str) -> str:
    """`text` with a trailing `--` comment dropped, for the message only.

    Whether to report is `hidden_code`'s decision and this does not touch it; this only
    keeps a line comment the author wrote after the hidden code out of the quotation.
    String and character literals are skipped so a `--` inside one is not read as a
    comment, and a result that came out empty falls back to the whole text rather than
    quoting nothing.
    """
    index = 0
    while index < len(text):
        if text.startswith("--", index):
            return text[:index].strip() or text
        if text[index] == '"':
            index, _line, _line_start = skip_string(text, index, 1, 0)
            continue
        if text[index] == "'" and not is_identifier_tail(text, index - 1):
            skipped = skip_character_literal(text, index)
            if skipped is not None:
                index = skipped
                continue
        index += 1
    return text


def violations(path: Path, source: str) -> list[str]:
    """Every place in `source` where a block comment at the left margin hides what follows
    it. A comment that opens part-way into a line is an annotation inside some larger piece
    of syntax and is skipped however many lines it spans; see the module docstring."""
    found = []
    for _open_line, open_column, close_line, trailing in block_comments(source):
        if open_column != 0:
            continue
        hidden = hidden_code(trailing)
        if not hidden:
            continue
        found.append(
            f"{path}:{close_line}: a block comment that starts its line is followed by "
            f"{quoted_code(hidden)!r} on the line where it ends"
        )
    return found


def tracked_lean_sources() -> list[Path]:
    """Tracked and untracked-but-not-ignored Lean sources, vendored trees excluded.

    `git ls-files` lists the current directory downwards, so `main` moves to the repository
    root before calling this: run from a subdirectory it would otherwise scan a subtree and
    report a clean tree, and the vendored filter below would have nothing to match.
    """
    paths: list[str] = []
    for arguments in (["ls-files", "-z", "--", "*.lean"],
                      ["ls-files", "--others", "--exclude-standard", "-z", "--", "*.lean"]):
        output = subprocess.run(["git", *arguments], check=True, text=True,
                                stdout=subprocess.PIPE).stdout
        paths.extend(entry for entry in output.split("\0") if entry)
    selected = [Path(path) for path in sorted(set(paths))
                if Path(path).parts[0] not in EXCLUDED_TOP_LEVEL]
    return [path for path in selected if path.is_file()]


def expand(arguments: list[str]) -> list[Path]:
    """The Lean sources named by `arguments`: files as given, directories recursively.
    Resolved against the caller's directory, which is why `main` does not move first when
    it has arguments."""
    selected: list[Path] = []
    for argument in arguments:
        path = Path(argument)
        if path.is_dir():
            selected.extend(sorted(path.rglob("*.lean")))
        else:
            selected.append(path)
    return selected


def main(arguments: list[str]) -> int:
    root = REPOSITORY_ROOT
    if arguments[:1] == ["--root"]:
        if len(arguments) != 2:
            print("comment fences: --root takes one directory and no paths.", file=sys.stderr)
            return 2
        root = Path(arguments[1])
        arguments = []
    try:
        if arguments:
            paths = expand(arguments)
        else:
            os.chdir(root)
            paths = tracked_lean_sources()
    except (OSError, subprocess.CalledProcessError) as error:
        # Exit 2, never 1: a broken file listing is an infrastructure failure, and must not
        # be reported as if the sources had been read and found wanting.
        print(f"comment fences: cannot list Lean sources: {error}", file=sys.stderr)
        return 2
    if not paths:
        print("comment fences: no Lean sources to check.", file=sys.stderr)
        return 2
    found = []
    for path in paths:
        try:
            source = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as error:
            # Same reasoning: a file that cannot be decoded has not been read and found
            # wanting either. `UnicodeDecodeError` is a `ValueError`, not an `OSError`.
            print(f"comment fences: {path}: {error}", file=sys.stderr)
            return 2
        found.extend(violations(path, source))
    if found:
        for message in found:
            print(f"ERROR: {message}", file=sys.stderr)
        # "what follows", not "the declaration": the rule is positional, so what follows
        # can also be a term, a field, a tactic, a list element or a second comment.
        print(f"Comment fences: {len(found)} block comment(s) hide what follows them. "
              "Move what follows to its own line; a reader scanning the left margin "
              "cannot see it where it is.", file=sys.stderr)
        return 1
    print(f"Comment fences: OK ({len(paths)} Lean sources).")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
