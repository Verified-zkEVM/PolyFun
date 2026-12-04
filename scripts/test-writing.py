#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Tests for the advisory writing checker, `scripts/check-writing.py`, and for
`scripts/polyfun_scripts.py`, which runs it for projects that depend on PolyFun."""

from __future__ import annotations

from contextlib import ExitStack
import errno
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parent


def load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# The checker imports `lean_lexer` from this directory.
sys.path.insert(0, str(SCRIPTS))
WRITING = load("check_writing", "check-writing.py")
WRITING.configure(SCRIPTS.parent)
DOWNSTREAM = load("polyfun_scripts", "polyfun_scripts.py")
# Tests that print GitHub output must not append to the job summary of the CI step that runs them.
os.environ.pop("GITHUB_STEP_SUMMARY", None)


def findings(text: str, path: str = "doc.md") -> list[str]:
    blocks = WRITING.file_blocks(path, text)
    return sorted({item.rule for item in WRITING.check_blocks(blocks)})


def blocks(text: str, path: str = "doc.md") -> list[str]:
    return [block.text for block in WRITING.file_blocks(path, text)]


def settings(**values):
    """Patch the checker's settings, given by their names in `scripts/check-writing.toml`."""
    return mock.patch.multiple(WRITING, **{name.upper(): value for name, value in values.items()})


def located(text: str, path: str = "doc.md") -> list[tuple[int, str]]:
    """The line and rule of every finding, in order."""
    return [(item.line, item.rule)
            for item in WRITING.check_blocks(WRITING.file_blocks(path, text))]


class SettingsTests(unittest.TestCase):
    """`configure` reads a project's `scripts/check-writing.toml`."""

    def configured(self, settings: str) -> dict[str, object]:
        names = ["ROOT", "VOCABULARY", "EXCLUDED_PREFIXES", "EXCLUDED_FILES", "HISTORY_SCOPE",
                 "PROCEDURAL_PATHS", "PROCEDURAL_CHECKBOX_ITEMS", "PROCEDURAL_ORDERED_ITEMS",
                 "DESCRIPTIVE_LIMIT", "PROCEDURAL_LIMIT"]
        saved = {name: getattr(WRITING, name) for name in names}
        self.addCleanup(lambda: [setattr(WRITING, name, value) for name, value in saved.items()])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "scripts" / "check-writing.toml").write_text(settings, encoding="utf-8")
            WRITING.configure(root)
            return {name: getattr(WRITING, name) for name in names} | {"root": root}

    def test_settings_set_the_project_paths_and_policy(self) -> None:
        values = self.configured(
            'vocabulary = "docs/words.md"\nexcluded_prefixes = ["gen/"]\n'
            'excluded_files = ["All.lean"]\nhistory_scope = \'^docs/\'\n'
            'procedural_paths = ["AGENTS.md"]\nprocedural_checkbox_items = true\n'
            'descriptive_limit = 32\nprocedural_limit = 22\n')
        self.assertEqual(values["VOCABULARY"], values["root"] / "docs" / "words.md")
        self.assertEqual(values["EXCLUDED_PREFIXES"], ("gen/",))
        self.assertEqual(values["EXCLUDED_FILES"], frozenset({"All.lean"}))
        self.assertEqual(values["HISTORY_SCOPE"].pattern, "^docs/")
        self.assertEqual(values["PROCEDURAL_PATHS"], ("AGENTS.md",))
        self.assertTrue(values["PROCEDURAL_CHECKBOX_ITEMS"])
        self.assertFalse(values["PROCEDURAL_ORDERED_ITEMS"])
        self.assertEqual(values["DESCRIPTIVE_LIMIT"], 32)
        self.assertEqual(values["PROCEDURAL_LIMIT"], 22)

    def test_only_the_vocabulary_is_required(self) -> None:
        values = self.configured('vocabulary = "words.md"\n')
        self.assertEqual(values["EXCLUDED_PREFIXES"], ())
        self.assertEqual(values["HISTORY_SCOPE"].pattern, r"\.lean$")
        self.assertEqual(values["PROCEDURAL_PATHS"], ())
        self.assertEqual(values["DESCRIPTIVE_LIMIT"], 25)
        self.assertEqual(values["PROCEDURAL_LIMIT"], 20)

    def test_broken_settings_are_errors(self) -> None:
        cases = [
            ("", "vocabulary"),
            ('vocabulary = "w.md"\nexclude = ["x/"]\n', "unknown settings: exclude"),
            ('vocabulary = "w.md"\nexcluded_prefixes = "x/"\n', "list of strings"),
            ('vocabulary = "w.md"\nprocedural_ordered_items = "yes"\n', "true or false"),
            ('vocabulary = "w.md"\nhistory_scope = "("\n', "not a regular expression"),
            ('vocabulary = "w.md"\ndescriptive_limit = 0\n', "positive whole number"),
            ('vocabulary = "w.md"\nprocedural_limit = "20"\n', "positive whole number"),
            ('vocabulary = "w.md"\ndescriptive_limit = true\n', "positive whole number"),
            ('vocabulary = \n', "check-writing.toml"),
        ]
        for settings, message in cases:
            with self.subTest(settings=settings), self.assertRaisesRegex(ValueError, message):
                self.configured(settings)

    def test_the_command_line_reports_broken_settings(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            for name in ("check-writing.py", "lean_lexer.py"):
                (root / "scripts" / name).write_bytes((SCRIPTS / name).read_bytes())
            (root / "scripts" / "check-writing.toml").write_text("colour = 1\n")
            result = subprocess.run([sys.executable, str(root / "scripts" / "check-writing.py"),
                                     "--stdin", "body"], input="Text.\n", capture_output=True,
                                    text=True, check=False)
        self.assertEqual(result.returncode, 2)
        self.assertIn("unknown settings: colour", result.stderr)


class DownstreamTests(unittest.TestCase):
    """`polyfun_scripts.py` runs the checker for a project that pins PolyFun."""

    def project(self, rev: str) -> Path:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        (root / "lake-manifest.json").write_text(json.dumps({
            "packagesDir": ".lake/packages",
            "packages": [{"name": "PolyFun", "rev": rev}]}))
        (root / "scripts").mkdir()
        (root / "scripts" / "check-writing.toml").write_text(
            'vocabulary = "words.md"\nhistory_scope = \'^notes/\'\n')
        (root / "words.md").write_text("## Words To Avoid\n\n| Avoid | Use |\n| - | - |\n"
                                       "| frobnicate | change |\n")
        return root

    def head(self) -> str:
        return subprocess.run(["git", "-C", str(SCRIPTS.parent), "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=True).stdout.strip()

    def test_the_pinned_revision_loads_with_the_project_settings(self) -> None:
        root = self.project(self.head())
        with mock.patch.dict(sys.modules):
            sys.modules.pop("check_writing", None)
            checker = DOWNSTREAM.writing_checker(root)
            self.assertIsNot(checker, WRITING)
            self.assertEqual(checker.VOCABULARY, root / "words.md")
            self.assertEqual(checker.HISTORY_SCOPE.pattern, "^notes/")

    def test_another_revision_is_an_error(self) -> None:
        with self.assertRaisesRegex(DOWNSTREAM.PinError, "pins 0{40}. Run `lake env true`"):
            DOWNSTREAM.check_pin(self.project("0" * 40))
        root = self.project("x")
        (root / "lake-manifest.json").write_text('{"packages": []}')
        with self.assertRaisesRegex(DOWNSTREAM.PinError, "pins no PolyFun revision"):
            DOWNSTREAM.check_pin(root)

    def test_run_reports_errors_as_status_two(self) -> None:
        def fail() -> int:
            raise DOWNSTREAM.PinError("stale")
        with mock.patch("sys.stderr", io.StringIO()) as error:
            with self.assertRaises(SystemExit) as result:
                DOWNSTREAM.run(fail)
        self.assertEqual(result.exception.code, 2)
        self.assertIn("stale", error.getvalue())


class WritingRuleTests(unittest.TestCase):
    def test_grammar_and_structure_are_left_to_review(self) -> None:
        for text in ["The verifier is rejecting the message.", "The lemma has changed.",
                     "Leading coefficients aside, the lemma holds.", "Constructing a proof, the budget changes.",
                     "The bound holds. This is the main result.", "The code is linear; it is cyclic.",
                     "The code is linear — it is cyclic.", "Before making a change, run the tests.",
                     " ".join(["One sentence."] * 7)]:
            with self.subTest(text=text):
                self.assertEqual(findings(text), [])

    def test_vocabulary_is_parsed(self) -> None:
        general, history = WRITING.avoid_words()
        self.assertIn("utilize", general)
        self.assertIn("e.g.", general)
        self.assertIn("no longer", history)
        self.assertNotIn("now", history)
        self.assertNotIn("new", history)

    def test_sentence_length(self) -> None:
        with settings(descriptive_limit=25):
            self.assertEqual(findings(" ".join(["word"] * 26) + "."), ["S1"])
            self.assertEqual(findings(" ".join(["word"] * 25) + "."), [])
            self.assertEqual(findings("- " + " ".join(["word"] * 25) + "."), [])
        with settings(descriptive_limit=30):
            self.assertEqual(findings(" ".join(["word"] * 30) + "."), [])
            self.assertEqual(findings(" ".join(["word"] * 31) + "."), ["S1"])

    @settings(descriptive_limit=25, procedural_limit=20)
    def test_procedural_prose_comes_from_the_settings(self) -> None:
        words = " ".join(["word"] * 21) + "."
        # Without procedural settings, a numbered item uses the descriptive estimate.
        with settings(procedural_paths=(), procedural_checkbox_items=False,
                      procedural_ordered_items=False):
            for text in ("1. " + words, "- [ ] " + words, words):
                with self.subTest(text=text):
                    self.assertEqual(findings(text, "AGENTS.md"), [])
            self.assertEqual(findings("1. " + " ".join(["word"] * 26) + "."), ["S1"])
        # PolyFun: the first paragraph of an ordered item is a step.
        with settings(procedural_paths=(), procedural_checkbox_items=False,
                      procedural_ordered_items=True):
            self.assertEqual(findings("1. " + words), ["S1"])
            self.assertEqual(findings("1. Step.\n\n   " + words), [])
            self.assertEqual(findings("- " + words), [])
            self.assertEqual(findings("- [ ] " + words), [])
        # ArkLib: agent instructions, skills and checkbox items are procedural.
        with settings(procedural_paths=("AGENTS.md", "*/AGENTS.md", "docs/skills/*",
                                        "*/docs/skills/*"),
                      procedural_checkbox_items=True, procedural_ordered_items=False):
            self.assertEqual(findings("1. " + words), [])
            self.assertEqual(findings("- " + words), [])
            self.assertEqual(findings("- " + words, "AGENTS.md"), ["S1"])
            self.assertEqual(findings("- " + words, "ArkLib/AGENTS.md"), ["S1"])
            self.assertEqual(findings(words, "docs/skills/task.md"), ["S1"])
            self.assertEqual(findings("- [ ] " + words), ["S1"])
            self.assertEqual(findings("- [x] " + words), ["S1"])
            self.assertEqual(findings("<div>\n" + words + "\n</div>", "AGENTS.md"), ["S1"])
            self.assertNotIn("S1", findings("/-!\n1. " + words + "\n-/", "M.lean"))

    def test_text_in_parentheses_is_a_separate_sentence(self) -> None:
        inner = " ".join(["word"] * 40)
        self.assertEqual(findings(f"The bound holds ({inner})."), ["S1"])
        self.assertEqual(findings(f"The bound holds (see ({inner}))."), ["S1"])
        self.assertEqual(findings("The bound holds (for each code)."), [])

    def test_one_word_elements(self) -> None:
        sentence = ("The bound `Code.dist_le_of_mem (h : x ∈ C)` and $\\delta \\le 1 - \\sqrt{\\rho}$ "
                    "from [BCIKS20, Theorem 1.2] and [the page](https://example.org/a.b) hold "
                    "(for every code that this page lists) here.")
        self.assertEqual(findings(sentence), [])
        counted = WRITING.mask(sentence, collapse_parentheses=True)
        self.assertEqual(WRITING.word_count(counted), 13)

    def test_sentence_can_start_with_a_lowercase_filename(self) -> None:
        text = " ".join(["word"] * 20) + ". pr-scope.py " + " ".join(["word"] * 20) + "."
        self.assertEqual(findings(text), [])
        self.assertEqual(len(WRITING.sentences(text)), 2)

    def test_license_text_is_exempt_but_later_prose_is_checked(self) -> None:
        legal = "## Licensing\n\nEnsure these terms; do not change them.\n"
        self.assertEqual(findings(legal, "CONTRIBUTING.md"), [])
        nested = legal + "\n### Conditions\n\nWe utilize these terms.\n"
        self.assertEqual(findings(nested, "CONTRIBUTING.md"), [])
        resumed = nested + "\n## Next steps\n\nWe utilize the lemma.\n"
        self.assertEqual(findings(resumed, "CONTRIBUTING.md"), ["W1"])
        self.assertEqual(findings("Ensure these terms; do not change them.", "LICENSE.md"), [])
        fenced = "```md\n## License\n```\n\nWe utilize the lemma.\n"
        self.assertEqual(findings(fenced), ["W1"])

    def test_mathematical_terms_are_not_blanket_vocabulary_bans(self) -> None:
        for text in ["The following are equivalent.", "Every valid transcript has a witness.",
                     "The space is simply connected.", "This functor is essentially surjective.",
                     "Complete the pull request template."]:
            self.assertNotIn("W1", findings(text), text)


    def test_definition_description_is_still_checked(self) -> None:
        self.assertEqual(findings("- `δ` — We utilize the lemma."), ["W1"])

    def test_words(self) -> None:
        self.assertEqual(findings("Use a ring, e.g. the integers."), ["W7"])
        self.assertEqual(findings("We utilize the lemma."), ["W1"])
        self.assertEqual(findings("Set up the build."), ["W6"])
        self.assertEqual(findings("The word ends in a vowel."), [])
        self.assertEqual(findings("Don't run the build."), ["S5"])
        self.assertEqual(findings("The prover's message is short."), [])


    def test_history_words_apply_to_library_text_only(self) -> None:
        # VCVio's scope: the agent pages and the Lean sources.
        with settings(history_scope=re.compile(r"^(?:docs/agents/|AGENTS\.md$)|\.lean$")):
            for path in ["docs/agents/page.md", "AGENTS.md"]:
                self.assertEqual(findings("The lemma is no longer needed.", path), ["C3"], path)
            self.assertEqual(findings("-- The lemma is no longer needed.\n", "VCVio/A.lean"),
                             ["C3"])
            for path in ["body.md", "docs/reading/record.md", "docs/design/plan.md"]:
                self.assertEqual(findings("The lemma is no longer needed.", path), [], path)
            self.assertEqual(findings("The new code is now linear.", "docs/agents/page.md"), [])


    def test_cryptographic_terms_are_not_vocabulary_findings(self) -> None:
        for text in ["The simulator answers each query.", "The reduction is tight.",
                     "A negligible function is eventually below every inverse polynomial.",
                     "The forking lemma bounds the extraction probability."]:
            self.assertEqual(findings(text), [], text)

    def test_exempt_text(self) -> None:
        text = ("Avoid \"e.g.; it's robust\" in prose.\n\n# Heading; with e.g. a dash — here\n\n"
                "```\nlet x := 1; e.g.\n```\n\n<!-- e.g.; utilize -->\n")
        self.assertEqual(findings(text), [])

    def test_table_cells_and_header(self) -> None:
        text = "| Utilize this header | Use |\n|---|---|\n| We utilize this cell. | Fine. |\n"
        self.assertEqual(located(text), [(3, "W1")])
        # GitHub-flavoured Markdown allows rows without the outer pipes.
        text = ("Utilize this header | Heading\n--- | ---\nWe utilize a cell. | x\n"
                "y | We utilize another cell.\n")
        self.assertEqual(located(text), [(3, "W1"), (4, "W1")])

    def test_lists_and_quotes_end_or_prevent_a_table(self) -> None:
        text = "Column | Column\n--- | ---\nx | y\n- Carry\n  out the test.\n"
        self.assertEqual(located(text), [(4, "W6")])
        self.assertEqual(located("- We utilize one | two.\n--- | ---\n"), [(1, "W1")])
        self.assertEqual(located("> We utilize one | two.\n--- | ---\n"), [(1, "W1")])
        text = "> a | b\n> --- | ---\n> c | d\nWe utilize prose.\n"
        self.assertEqual(located(text), [(4, "W1")])

    def test_a_table_needs_a_matching_delimiter_row(self) -> None:
        self.assertEqual(located("| We utilize prose.\n"), [(1, "W1")])
        # Two header cells and one delimiter cell make a paragraph, not a table.
        self.assertEqual(located("We utilize a | b.\n:---\n"), [(1, "W1")])
        self.assertEqual(located("| a | b |\n|---|---|\n| c | d |\n\nWe utilize prose.\n"),
                         [(5, "W1")])
        # A single-column table needs no pipe in its header row.
        for delimiter in ("| --- |", ":---:", "---|"):
            text = f"We utilize a header\n{delimiter}\n| We utilize a cell. |\n\nWe utilize prose.\n"
            with self.subTest(delimiter=delimiter):
                self.assertEqual(located(text), [(3, "W1"), (5, "W1")])

    def test_escaped_pipes_do_not_split_cells(self) -> None:
        self.assertEqual(WRITING.table_cells("| `x \\| utilize` | ok |"), ["`x | utilize`", "ok"])
        self.assertEqual(WRITING.table_cells("| a | b"), ["a", "b"])
        text = "| Code | Note |\n|---|---|\n| `x \\| utilize` | ok |\n"
        self.assertEqual(findings(text), [])
        self.assertEqual(findings("| A | B |\n|---|---|\n| x \\| we utilize it | ok |\n"), ["W1"])

    def test_generated_regions_are_skipped(self) -> None:
        text = ("<!-- BEGIN AUTO:tactics -->\n| Name | Note |\n|---|---|\n"
                "| t | We utilize it. |\n<!-- END AUTO:tactics -->\n\nWe utilize this.\n")
        found = WRITING.check_blocks(WRITING.file_blocks("doc.md", text))
        self.assertEqual([(item.line, item.rule) for item in found], [(7, "W1")])
        self.assertEqual(findings("<!-- BEGIN AUTO:x --> <!-- END AUTO:x -->\nWe utilize this.\n"),
                         ["W1"])

    def test_generated_markers_must_stand_alone_and_match(self) -> None:
        # A marker shown in a code span is an example, not the start of a region.
        text = "Write `<!-- BEGIN AUTO:tactics -->` to start.\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(3, "W1")])
        # An indented marker is part of an indented code block.
        text = "    <!-- BEGIN AUTO:tactics -->\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(3, "W1")])
        # Only the end marker with the same name closes a region.
        text = ("<!-- BEGIN AUTO:a -->\nWe utilize it.\n<!-- END AUTO:b -->\nWe utilize it.\n"
                "<!-- END AUTO:a -->\nWe utilize prose.\n")
        self.assertEqual(located(text), [(6, "W1")])

    def test_vocabulary_section_is_found_by_heading_level(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "vocabulary.md"
            path.write_text("# Vocabulary\n\n### Words to avoid\n\n| Word | Rule |\n|---|---|\n"
                            '| "utilize" | W1 |\n\n#### Detail\n\n| "leverage" | W1 |\n\n'
                            '### Terms\n\n| "robust" | W1 |\n')
            general, _history = WRITING.avoid_words(path)
            self.assertEqual(general, ["utilize", "leverage"])
            path.write_text("# Vocabulary\n\nNo table here.\n")
            with self.assertRaises(ValueError):
                WRITING.avoid_words(path)

    def test_history_words_in_lean_and_docs(self) -> None:
        self.assertEqual(findings("/-- The lemma is renamed from `foo`. -/", "PolyFun/A.lean"),
                         ["C3"])
        self.assertEqual(findings("The API no longer exposes `bar`.", "docs/guides/itree.md"),
                         ["C3"])
        self.assertEqual(findings("The API no longer exposes `bar`.", "CONTRIBUTING.md"), [])

    def test_fixtures_are_not_checked(self) -> None:
        self.assertFalse(WRITING.checked_path("Examples/Parliament/Fixtures/draft/minutes.md"))
        self.assertFalse(WRITING.checked_path(
            "scripts/PolyFunAxiomSweepTestFixtures/Fixtures/Basic.lean"))

    def test_generated_umbrellas_are_not_checked(self) -> None:
        self.assertFalse(WRITING.checked_path("PolyFun.lean"))
        self.assertFalse(WRITING.checked_path("Examples/Parliament.lean"))
        self.assertTrue(WRITING.checked_path("PolyFun/PFunctor/Basic.lean"))
        self.assertTrue(WRITING.checked_path("docs/guides/itree.md"))

    def test_word_suggestions_are_optional(self) -> None:
        with mock.patch("sys.stdin", io.StringIO("We utilize this lemma.")):
            with mock.patch("sys.stdout", io.StringIO()) as output:
                self.assertEqual(WRITING.main(["check-writing.py", "--stdin", "body"]), 0)
        self.assertIn("1 writing suggestion(s)", output.getvalue())
        self.assertIn("leave clear, correct text alone", output.getvalue())


class LeanExtractionTests(unittest.TestCase):
    def test_doc_comments_and_line_numbers(self) -> None:
        source = ('/-! # Title\n\nWe utilize this module. -/\n'
                  'def f : Nat := 1 -- We utilize this value.\n'
                  'def s : String := "-- utilize is not a comment"\n'
                  '/-- The definition utilizes `x; y`. -/\n'
                  'theorem t : True := trivial\n')
        blocks = WRITING.lean_blocks("A.lean", source)
        lines = {block.line: block.text for block in blocks}
        self.assertIn(3, lines)
        self.assertIn(4, lines)
        self.assertIn(6, lines)
        self.assertNotIn(5, lines)
        rules = {(item.line, item.rule) for item in WRITING.check_blocks(blocks)}
        self.assertEqual(rules, {(3, "W1"), (4, "W1"), (6, "W1")})

    def test_interpolated_strings_and_guillemets_do_not_hide_comments(self) -> None:
        for code in ("def k := 1", "def k := s!\"{String.mk ['\"']} done\"",
                     "def «weird--name» := 1", "def k := s!\"a {\"b\"} c\""):
            with self.subTest(code=code):
                source = code + "\n/-- The definition utilizes a quote. -/\ndef y : Nat := 2\n"
                blocks = WRITING.lean_blocks("A.lean", source)
                rules = {(item.line, item.rule) for item in WRITING.check_blocks(blocks)}
                self.assertEqual(rules, {(2, "W1")})

    def test_comment_text_inside_interpolation_is_a_comment(self) -> None:
        source = 'def k := s!"literal -- utilize {1 -- We utilize this.\n}"\n'
        rules = {(item.line, item.rule)
                 for item in WRITING.check_blocks(WRITING.lean_blocks("A.lean", source))}
        self.assertEqual(rules, {(1, "W1")})

    def test_line_breaks_in_character_literals_keep_comment_lines(self) -> None:
        source = "def c : Char := '\n'\n/-- We utilize prose. -/\ndef y : Nat := 2\n"
        self.assertEqual(located(source, "A.lean"), [(3, "W1")])

    def test_character_literals_do_not_start_strings(self) -> None:
        source = ("def quote : Char := '\"'\n"
                  "def escaped : Char := '\\''\n"
                  "def x' : Nat := 1\n"
                  "/-- The definition utilizes a quote. -/\n"
                  "def y : Nat := 2\n")
        blocks = WRITING.lean_blocks("A.lean", source)
        rules = {(item.line, item.rule) for item in WRITING.check_blocks(blocks)}
        self.assertEqual(rules, {(4, "W1")})


class ChangedLineTests(unittest.TestCase):
    def setUp(self) -> None:
        # Keep fixture Git commands and checker reads independent of the contributor's setup.
        contexts = ExitStack()
        self.addCleanup(contexts.close)
        template = contexts.enter_context(tempfile.TemporaryDirectory())
        environment = {key: value for key, value in os.environ.items()
                       if not key.upper().startswith("GIT_")}
        environment.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_SYSTEM=os.devnull,
                           GIT_CONFIG_GLOBAL=os.devnull, GIT_TEMPLATE_DIR=template)
        contexts.enter_context(mock.patch.dict(os.environ, environment, clear=True))

    def test_only_changed_blocks_are_checked(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def run(*args: str) -> None:
                subprocess.run(["git", "-c", f"core.hooksPath={os.devnull}",
                                "-c", "commit.gpgSign=false", *args],
                               cwd=root, check=True, capture_output=True)

            run("init", "-q", "-b", "main")
            run("config", "user.email", "test@example.org")
            run("config", "user.name", "Test")
            (root / "page.md").write_text("Old text; with a semicolon.\n\nA clean line.\n")
            run("add", "page.md")
            run("commit", "-q", "-m", "base")
            run("checkout", "-q", "-b", "topic")
            (root / "page.md").write_text(
                "Old text; with a semicolon.\n\nA clean line.\n\nNew text; also bad.\n")
            (root / "untracked.md").write_text("Untracked; ignored.\n")
            with mock.patch.object(WRITING, "ROOT", root):
                blocks = WRITING.changed_blocks("main")
            self.assertEqual([block.line for block in blocks], [5])

    def test_unchanged_symbolic_alias_does_not_repeat_the_target(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def run(*args: str) -> None:
                subprocess.run(["git", "-c", f"core.hooksPath={os.devnull}",
                                "-c", "commit.gpgSign=false", *args],
                               cwd=root, check=True, capture_output=True)

            run("init", "-q", "-b", "main")
            run("config", "user.email", "test@example.org")
            run("config", "user.name", "Test")
            (root / "AGENTS.md").write_text("A clean line.\n")
            (root / "CLAUDE.md").symlink_to("AGENTS.md")
            run("add", "AGENTS.md", "CLAUDE.md")
            run("commit", "-q", "-m", "base")
            run("checkout", "-q", "-b", "topic")
            (root / "AGENTS.md").write_text("A clean line.\n\nNew text; also bad.\n")
            run("add", "AGENTS.md")
            run("commit", "-q", "-m", "topic")
            with mock.patch.object(WRITING, "ROOT", root):
                blocks = WRITING.changed_blocks("main")
            self.assertEqual([(block.path, block.line) for block in blocks], [("AGENTS.md", 3)])


class CommandLineTests(unittest.TestCase):
    def run_main(self, *args: str, stdin: str = "") -> tuple[int, str]:
        output = io.StringIO()
        with mock.patch("sys.stdin", io.StringIO(stdin)), mock.patch("sys.stdout", output):
            code = WRITING.main(["check-writing.py", *args])
        return code, output.getvalue()

    def test_findings_are_advisory(self) -> None:
        code, output = self.run_main("--stdin", "body", stdin="Don't run the build.\n")
        self.assertEqual(code, 0)
        self.assertIn("[S5]", output)

    def test_github_output_uses_warnings_and_escapes_data(self) -> None:
        code, output = self.run_main("--stdin", "body", "--github",
                                     stdin="We utilize 100% of it " + "word " * 26 + ".\n")
        self.assertEqual(code, 0)
        self.assertIn("::warning title=Writing W1::", output)
        self.assertIn("100%25", output)
        self.assertNotIn("::error", output)

    def test_files_are_checked(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "page.md"
            path.write_text("A clean line.\n")
            code, output = self.run_main(str(path))
        self.assertEqual(code, 0)
        self.assertIn("No writing suggestions.", output)

    def test_symlink_directory_and_loops_are_advisory(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "directory").mkdir()
            (root / "directory.md").symlink_to("directory", target_is_directory=True)
            (root / "loop.md").symlink_to("loop.md")
            (root / "a.md").symlink_to("b.md")
            (root / "b.md").symlink_to("a.md")
            good = root / "good.md"
            good.write_text("We utilize prose.\n")
            for name in ["directory.md", "loop.md", "a.md"]:
                with self.subTest(name=name):
                    code, output = self.run_main(str(root / name), str(good))
                    self.assertEqual(code, 0)
                    self.assertIn("[Input]", output)
                    self.assertIn("symlink", output)
                    self.assertIn("[W1]", output)

    def test_other_input_errors_still_fail(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in [root, root / "missing.md"]:
                with self.subTest(path=path), mock.patch("sys.stderr", io.StringIO()):
                    with self.assertRaises(SystemExit) as result:
                        self.run_main(str(path))
                    self.assertEqual(result.exception.code, 2)
            target = root / "target.md"
            target.write_text("Clean prose.\n")
            original = Path.read_text

            def denied(path: Path, *args, **kwargs):
                if path == target:
                    raise PermissionError(errno.EACCES, "permission denied")
                return original(path, *args, **kwargs)

            with mock.patch.object(Path, "read_text", denied), \
                    mock.patch("sys.stderr", io.StringIO()) as error:
                with self.assertRaises(SystemExit) as result:
                    self.run_main(str(target))
                self.assertEqual(result.exception.code, 2)
                self.assertIn("permission denied", error.getvalue())

    def test_valid_symlink_is_input_without_a_target_read(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "target.md"
            target.write_text("Clean prose.\n\nLater prose; checked only by its own path.\n")
            link = root / "link.md"
            link.symlink_to("target.md")
            original = Path.read_text

            def no_target_read(path: Path, *args, **kwargs):
                if path in {link, target}:
                    self.fail("A symlink source must not read its target.")
                return original(path, *args, **kwargs)

            with mock.patch.object(Path, "read_text", no_target_read):
                code, output = self.run_main(str(link))
            self.assertEqual(code, 0)
            self.assertIn(f"{link}:1: [Input]", output)
            self.assertNotIn("[W1]", output)

    def test_configuration_error_test_finishes_with_stdin_open(self) -> None:
        command = [sys.executable, "-B", str(Path(__file__).resolve()),
                   "ChangedFileRegressionTests.test_missing_base_and_broken_configuration_are_errors"]
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT) as process:
            try:
                process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
                self.fail("The configuration-error test did not finish with stdin open.")
            self.assertFalse(process.stdin.closed)
            output = process.stdout.read().decode()
            self.assertEqual(process.returncode, 0, output)

    def test_findings_are_warnings_and_exit_code_is_zero(self) -> None:
        with mock.patch("sys.stdin", io.StringIO("We utilize the lemma; it holds.\n")):
            with mock.patch("sys.stdout", io.StringIO()) as output:
                self.assertEqual(WRITING.main(["check-writing.py", "--stdin", "body", "--github"]), 0)
        self.assertIn("::warning title=Writing W1::", output.getvalue())
        self.assertNotIn("::error", output.getvalue())

    def test_annotation_data_is_escaped(self) -> None:
        finding = WRITING.Finding("doc.md", 1, "S5", "A message %0A", "excerpt")
        with mock.patch("sys.stdout", io.StringIO()) as output:
            WRITING.report([finding], github=True, label_is_file=True)
        self.assertIn("%250A", output.getvalue())

    def test_indented_lean_prose_is_checked_but_markdown_code_is_not(self) -> None:
        examples = [('/-!\n    We utilize indented prose.\n-/', 2),
                    ('/-- First line.\n\n        We utilize the second paragraph.\n-/', 3)]
        for text, line in examples:
            with self.subTest(text=text):
                found = WRITING.check_blocks(WRITING.file_blocks('Module.lean', text))
                self.assertEqual([item.line for item in found if item.rule == 'W1'], [line])
        self.assertNotIn('W1', findings('    Utilize exempt code.', 'page.md'))
        self.assertNotIn('W1', findings('/-!\n```lean\nutilize exempt code\n```\n-/', 'Module.lean'))

    def test_github_summary_contains_all_findings_as_escaped_text(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            summary = Path(directory) / 'summary.md'
            items = [WRITING.Finding('<tag>.md', index, 'W1', 'Review <text>.', 'utilize')
                     for index in range(1, 13)]
            with mock.patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary)):
                with mock.patch('sys.stdout', io.StringIO()):
                    WRITING.report(items, True, True)
            text = summary.read_text()
            self.assertIn('12 writing suggestion(s)', text)
            self.assertIn('&lt;tag&gt;.md:12:', text)
            self.assertNotIn('<tag>', text)


class WritingRegressionTests(unittest.TestCase):
    def test_findings_point_to_the_source_line(self) -> None:
        text = ('The [reference](https://example.org/a(b)) and `x` agree.\n'
                'The quoted "a; b" is code here.\n'
                'We utilize the last line.\n')
        found = WRITING.check_blocks(WRITING.file_blocks('page.md', text))
        item = next(f for f in found if f.rule == 'W1')
        self.assertEqual(item.line, 3)
        self.assertEqual(item.excerpt, 'utilize')
        self.assertNotIn('Code', item.excerpt)

    def test_line_numbers_in_lists_and_lean_comments(self) -> None:
        cases = [('- First line.\n  We utilize the second line.\n', 'page.md', 2),
                 ('/-! First line.\nWe utilize the second line.\n-/', 'A.lean', 2),
                 ('-- First line.\n-- We utilize the second line.\n', 'A.lean', 2)]
        for text, path, line in cases:
            with self.subTest(path=path, text=text):
                found = WRITING.check_blocks(WRITING.file_blocks(path, text))
                self.assertEqual([f.line for f in found if f.rule == 'W1'], [line])

    def test_word_findings_keep_source_spelling_and_line(self) -> None:
        text = 'A clean line with `code`.\nWe utilize the lemma.\n'
        found = WRITING.check_blocks(WRITING.file_blocks('page.md', text))
        self.assertEqual([(f.line, f.excerpt) for f in found if f.rule == 'W1'], [(2, 'utilize')])

    @settings(descriptive_limit=25)
    def test_parenthetical_length_finding_points_inside_the_parenthesis(self) -> None:
        text = 'A short sentence (\n' + ' '.join(['word'] * 30) + ').'
        found = WRITING.check_blocks(WRITING.file_blocks('page.md', text))
        self.assertEqual([f.line for f in found if f.rule == 'S1'], [2])


    def test_latin_abbreviations_have_one_finding(self) -> None:
        for word in ['e.g.', 'i.e.', 'etc.', 'cf.', 'resp.']:
            pattern = WRITING.word_pattern([word])
            blocks = WRITING.file_blocks('page.md', f'Use {word} here.')
            found = [f for b in blocks for f in WRITING.check_block(b, pattern, None)]
            self.assertEqual([f.rule for f in found], ['W7'])

    def test_final_e_verbs_keep_ing_inflections(self) -> None:
        pattern = WRITING.word_pattern(['ensure', 'utilize', 'leverage'])
        for word in ['ensure', 'ensures', 'ensured', 'ensuring', 'utilizing', 'leveraging']:
            self.assertIsNotNone(pattern.fullmatch(word), word)
        self.assertIsNone(pattern.fullmatch('reassuring'))

    def test_fences_use_their_opening_character_and_length(self) -> None:
        for opening, inner in [('~~~~', '```'), ('````', '```'), ('~~~', '```')]:
            text = f'{opening}\n{inner}\nUtilize ignored code.\n{opening}\n\nWe utilize prose.\n'
            found = WRITING.check_blocks(WRITING.file_blocks('page.md', text))
            self.assertEqual([(f.line, f.rule) for f in found], [(6, 'W1')])

    def test_code_that_is_not_a_fence_does_not_hide_later_prose(self) -> None:
        cases = [("```sample```\n\nWe utilize prose.\n", [(3, "W1")]),
                 ("    ```\n    Utilize example code.\n\nWe utilize prose.\n", [(4, "W1")]),
                 ("- Item.\n\n    ```\n    Utilize code.\n    ```\n\nWe utilize prose.\n",
                  [(7, "W1")])]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_fences_in_block_quotes(self) -> None:
        text = "> ```\n> Utilize code.\n>\n> Utilize code.\n> ```\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(7, "W1")])
        # A quoted example inside a fence stays code: only the fence's own quote level counts.
        text = ("```markdown\n> ```text\n> Utilize code.\n> ```\n```\n\nWe utilize prose.\n")
        self.assertEqual(located(text), [(7, "W1")])
        self.assertEqual(located("/-!\n" + text + "-/\n", "A.lean"), [(8, "W1")])
        text = "> ```\n> > ```\n> Utilize code.\n> ```\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(6, "W1")])
        # The end of the block quote also ends a fence that has no closing line.
        text = "> ```\n> Utilize code.\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(4, "W1")])

    def test_fences_in_list_items(self) -> None:
        # Each expectation matches how cmark-gfm renders the input. Tilde fences keep the
        # inline code-span mask from hiding a fence that the checker misses.
        cases = [
            # A fence can open on the list marker's line.
            ("- ~~~lean\n  Utilize code.\n  ~~~\n\nWe utilize prose.\n", [(5, "W1")]),
            # The end of the list item also ends a fence that has no closing line.
            ("- Item.\n\n  ~~~\n  Utilize code.\n\nWe utilize prose.\n", [(6, "W1")]),
            ("- ~~~\n  Utilize code.\nWe utilize prose.\n", [(3, "W1")]),
            ("- Outer.\n  - Inner.\n\n    ~~~\n    Utilize code.\n\n  We utilize prose.\n",
             [(7, "W1")]),
            # Indentation counts from the item's content, also for a quoted fence.
            ("1. Item.\n\n       ~~~\n       Utilize code.\n       ~~~\n\n   We utilize prose.\n",
             [(7, "W1")]),
            ("- Item.\n\n    > ~~~\n    > Utilize code.\n    > ~~~\n\nWe utilize prose.\n",
             [(7, "W1")]),
            # Four spaces beyond the item's content make indented code.
            ("- Item.\n\n      ~~~\n      Utilize code.\n      ~~~\n\n  We utilize prose.\n",
             [(7, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)
        text = "1. Item.\n\n       ```\n       Utilize code.\n       ```\n\n   We utilize prose.\n"
        self.assertEqual(blocks(text), ["Item.", "We utilize prose."])

    def test_containers_follow_source_order(self) -> None:
        # Block quote and list markers are read in the order they appear on the line.
        cases = [
            ("- > ~~~\n  > Utilize code.\n  > ~~~\n\nWe utilize prose.\n", [(5, "W1")]),
            ("> - ~~~\n>   Utilize code.\n>   ~~~\n\nWe utilize prose.\n", [(5, "W1")]),
            ("> - ~~~\n>   Utilize code.\n>\n>   Utilize code.\n>   ~~~\n\nWe utilize prose.\n",
             [(7, "W1")]),
            # A quoted list item continues on a line indented after the quote marker.
            ("> 12. Item.\n>     ~~~\n>     Utilize code.\n>     ~~~\n\nWe utilize prose.\n",
             [(6, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_list_markers_follow_commonmark(self) -> None:
        cases = [
            # Ten digits do not make an ordered list marker.
            ("1234567890. ~~~\n            We utilize prose.\n\nWe utilize prose.\n",
             [(2, "W1"), (4, "W1")]),
            # Only a bullet or the number 1 can interrupt a paragraph.
            ("Intro.\n2. ~~~\n   We utilize prose.\n\nWe utilize prose.\n",
             [(3, "W1"), (5, "W1")]),
            ("Intro.\n1. ~~~\n   Utilize code.\n\nWe utilize prose.\n", [(5, "W1")]),
            # A lazy continuation line keeps the list item open.
            ("123. Item.\n  We utilize prose.\n\n     ~~~\n     Utilize code.\n     ~~~\n\n"
             "We utilize prose.\n", [(2, "W1"), (8, "W1")]),
            # A thematic break ends the list, so the indented fence below is indented code.
            ("123. Item.\n---\n\n     ~~~\n     Utilize code.\n\nWe utilize prose.\n", [(7, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_closing_fence_has_at_most_three_spaces_of_indentation(self) -> None:
        text = "```\nUtilize code.\n    ```\nUtilize code.\n```\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(7, "W1")])
        self.assertEqual(located("```\nUtilize code.\n   ```\nWe utilize prose.\n"), [(4, "W1")])
        # In a Lean comment the closing fence may be indented as far as the opening fence. The
        # line at the margin keeps Lean from removing the indentation.
        text = ("/-- Doc.\n\n    ~~~lean\n    Utilize code.\n    ~~~\n\nWe utilize prose.\n"
                "~~~\nUtilize code.\n    ~~~\nUtilize code.\n~~~\nWe utilize prose. -/\n")
        self.assertEqual(located(text, "A.lean"), [(7, "W1"), (13, "W1")])

    def test_lean_doc_comments_lose_their_common_indentation(self) -> None:
        # Lean removes the common indentation of a declaration's doc comment, so the quoted
        # fence below starts near the margin and holds code.
        for first in ("/-- First line.\n", "/--\n"):
            text = first + "    > ~~~\n    > Utilize code.\n    > ~~~\n  We utilize prose. -/\n"
            with self.subTest(first=first):
                self.assertEqual(located(text, "A.lean"), [(5, "W1")])
        # Lean counts a tab as one character, so two characters go from each line here.
        text = "/-- Lead.\n\t  > ~~~\n\t  > Utilize code.\n\t  > ~~~\n  We utilize prose. -/\n"
        self.assertEqual(located(text, "A.lean"), [(5, "W1")])
        self.assertEqual(WRITING.lean_dedent(" Lead.\n  two\n      four"), "Lead.\ntwo\n    four")
        self.assertEqual(WRITING.lean_dedent("\n    > a\n  b"), "\n> a\nb")
        self.assertEqual(WRITING.lean_dedent(" Lead.\n\t  > a\n  b\tc"), "Lead.\n > a\nb\tc")
        # Lean trims the start before it measures, so the first text line does not count.
        self.assertEqual(WRITING.lean_dedent("\n    Lead.\n        > a\n        > b"),
                         "\nLead.\n> a\n> b")
        text = "/--\n    Lead.\n        > ~~~\n        > Utilize code.\n        > ~~~\n-/\n"
        self.assertEqual(located(text, "A.lean"), [])
        # Lean stores a module doc without removing indentation, so the four-space lines
        # continue the paragraph and are prose.
        text = "/-! Lead.\n    > ~~~\n    > We utilize prose.\n    > ~~~\n  We utilize prose. -/\n"
        self.assertEqual(located(text, "A.lean"), [(3, "W1"), (5, "W1")])
        # In a paragraph, a four-space fence is text, not a fence.
        text = "/-- Lead.\n    ~~~\nWe utilize prose.\n    ~~~\nWe utilize prose. -/\n"
        self.assertEqual(located(text, "A.lean"), [(3, "W1"), (5, "W1")])

    def test_setext_headings_are_headings(self) -> None:
        self.assertEqual(located("We utilize a heading\n===\n\nWe utilize prose.\n"), [(4, "W1")])
        text = "We utilize a heading\nthat continues\n--\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(5, "W1")])
        # After a list item, the line is a thematic break.
        text = "- We utilize an item.\n---\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(1, "W1"), (4, "W1")])
        # A setext heading also ends the licence section.
        text = "License\n=======\n\nWe utilize legal text.\n\nOther\n=====\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(9, "W1")])

    def test_a_setext_underline_belongs_to_its_container(self) -> None:
        cases = [
            # The unquoted line ends the block quote and is a thematic break.
            ("> We utilize prose.\n---\n\nWe utilize prose.\n", [(1, "W1"), (4, "W1")]),
            ("- Item.\n\n  > We utilize prose.\n  ---\n\nWe utilize prose.\n",
             [(3, "W1"), (6, "W1")]),
            # Inside the same container the paragraph becomes a heading.
            ("> Utilize heading.\n> ---\n\nWe utilize prose.\n", [(4, "W1")]),
            ("- Utilize heading.\n  ---\n\nWe utilize prose.\n", [(4, "W1")]),
            ("12. Item.\n\n    Utilize heading.\n    ===\n\nWe utilize prose.\n", [(6, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_table_delimiter_has_at_most_three_spaces_of_indentation(self) -> None:
        self.assertEqual(located("We utilize prose.\n    :---:\n\nWe utilize prose.\n"),
                         [(1, "W1"), (4, "W1")])
        self.assertEqual(located("> We utilize prose.\n>     :---:\n\nWe utilize prose.\n"),
                         [(1, "W1"), (4, "W1")])
        # The delimiter's indentation counts from the list item's content.
        text = "- Item.\n\n  Utilize label.\n  :---:\n  | We utilize a cell. |\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(5, "W1"), (7, "W1")])
        text = "> Utilize label.\n> :---:\n> | We utilize a cell. |\n"
        self.assertEqual(located(text), [(3, "W1")])

    def test_github_drops_cells_beyond_the_header(self) -> None:
        self.assertEqual(located("Label\n:---:\nfirst | utilize\n\nWe utilize prose.\n"),
                         [(5, "W1")])

    def test_a_closing_fence_has_only_spaces_and_tabs_after_it(self) -> None:
        text = "~~~\nUtilize code.\n~~~\u00a0\nUtilize code.\n~~~\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(7, "W1")])

    def test_pre_blocks_hold_no_prose(self) -> None:
        self.assertEqual(located("<pre>\nUtilize code.\n</pre>\n\nWe utilize prose.\n"),
                         [(5, "W1")])
        self.assertEqual(located("<PRE class=x>Utilize code.</PRE>\nWe utilize prose.\n"),
                         [(2, "W1")])

    def test_indented_code_ends_a_table(self) -> None:
        text = "Label\n:---:\ncell\n    Utilize code.\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(6, "W1")])

    def test_html_comments_in_table_cells_are_hidden(self) -> None:
        text = "Label | Other\n--- | ---\ncell | <!-- Utilize hidden. --> We utilize text.\n"
        self.assertEqual(located(text), [(3, "W1")])
        # An unclosed comment marker is text.
        text = "Label | Other\n--- | ---\ncell | <!-- We utilize text.\n"
        self.assertEqual(located(text), [(3, "W1")])

    def test_an_unclosed_cell_comment_keeps_earlier_comments_hidden(self) -> None:
        text = "Label | Other\n--- | ---\ncell | <!-- Utilize hidden. --> Field <!-- open\n"
        self.assertEqual(located(text), [])
        text = "Label | Other\n--- | ---\ncell | <!-- Utilize hidden. --> We utilize <!-- open\n"
        self.assertEqual(findings(text), ["W1"])

    def test_an_escaped_backtick_does_not_open_a_code_span(self) -> None:
        self.assertEqual(located("The mark \\` utilizes text `.\n"), [(1, "W1")])
        text = "Label | Other\n--- | ---\ncell | \\` We utilize text. `\n"
        self.assertEqual(located(text), [(3, "W1")])
        # Two backslashes escape each other, so the backtick opens a code span.
        self.assertEqual(located("The text \\\\`utilize` is code.\n"), [])

    def test_a_raw_html_block_ends_at_any_of_its_closing_tags(self) -> None:
        self.assertEqual(located("<textarea>\n</pre>\nWe utilize prose.\n</textarea>\n"),
                         [(3, "W1")])
        self.assertEqual(located("> <textarea>\n> </pre>\n> We utilize prose.\n"), [(3, "W1")])

    def test_html_blocks_that_end_at_a_blank_line(self) -> None:
        cases = [
            # A raw HTML tag inside another HTML block does not open a raw block.
            ("<details>\n<textarea>\n\nWe utilize prose.\n</textarea>\n", [(4, "W1")]),
            ("<span class=\"a\">\n<textarea>\n\nWe utilize prose.\n", [(4, "W1")]),
            # A fence inside an HTML block is text.
            ("<details>\n~~~\nWe utilize text.\n~~~\n</details>\n", [(3, "W1")]),
            # A line that only holds a tag cannot interrupt a paragraph.
            ("Intro.\n<span>\n<textarea>\nUtilize raw.\n</textarea>\n", []),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_html_blocks_interrupt_lazy_paragraphs_and_end_tables(self) -> None:
        # The HTML block starts outside the block quote, so the quote's text ends at line 1.
        text = "> We utilize a quote.\n<div>\nThe <pre> tag.\n"
        self.assertEqual([block.text for block in WRITING.markdown_blocks("doc.md", text)],
                         ["We utilize a quote.", "The       tag."])
        text = "Label | Other\n--- | ---\n<details>\nWe utilize | text.\n"
        self.assertEqual([block.text for block in WRITING.markdown_blocks("doc.md", text)],
                         ["We utilize | text."])

    def test_comments_in_html_blocks_keep_line_numbers(self) -> None:
        cases = [
            ("<div>\n<!-- comment -->\nWe utilize text.\n</div>\n", [(3, "W1")]),
            ("> <span>\n> <!-- first -->\n> <!-- second -->\n> We utilize text.\n", [(4, "W1")]),
            # A no-break space does not make a blank line, so the HTML block goes on.
            ("<span>\n \n~~~\nWe utilize text.\n~~~\n</span>\n", [(4, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_tag_lines_after_tables_and_containers(self) -> None:
        cases = [
            ("A\n:---:\nrow\n<span title='x'>\nvalue | We utilize text.\n</span>\n", [(5, "W1")]),
            ("A\n:---:\nrow\n</span>\nvalue | We utilize text.\n", [(5, "W1")]),
            ("> Intro.\n<span>\nText.\n~~~\nWe utilize text.\n~~~\n", [(5, "W1")]),
            # In the paragraph's own container, a tag line continues the paragraph.
            ("Intro.\n<span>\n~~~\nUtilize code.\n~~~\n", []),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_tag_lines_follow_the_gfm_grammar(self) -> None:
        cases = [
            # Attribute names are ASCII, and an unquoted value cannot hold `=`.
            ("<span aé=x>\n~~~\nUtilize code.\n~~~\n", []),
            ("<span a=custom=broken>\n~~~\nUtilize code.\n~~~\n", []),
            # A no-break space can be part of an unquoted value.
            ("<span a=x y>\n~~~\nWe utilize text.\n~~~\n", [(3, "W1")]),
            # Only the whole names pre, script, style and textarea open a raw block.
            ("<pre-note data-x='a > b'>\n~~~\nWe utilize text.\n~~~\n", [(3, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_an_escaped_backtick_leaves_the_rest_of_its_run(self) -> None:
        self.assertEqual(located("Example \\``Utilize code.` done.\n"), [])
        self.assertEqual(located("Example \\```Utilize code.`` done.\n"), [])
        self.assertEqual(located("Example `code` \\`We utilize text.` done.\n"), [(1, "W1")])
        # Inside a code span, a backslash is literal.
        self.assertEqual(located("Example `Utilize code.\\` We utilize text.\n"), [(1, "W1")])

    def test_an_indented_marker_in_an_html_block_is_text(self) -> None:
        text = "<details>\n    <!-- BEGIN AUTO:x -->\n~~~\nWe utilize text.\n~~~\n</details>\n"
        self.assertEqual(located(text), [(4, "W1")])

    def test_many_unclosed_markers_are_handled_in_one_pass(self) -> None:
        text = "<!-- BEGIN AUTO:x -->\n" * 1500 + "We utilize prose.\n"
        self.assertEqual(located(text), [(1501, "W1")])

    def test_block_structure_comes_before_code_spans(self) -> None:
        cases = [
            # A line that starts with `<!--` opens a comment block, so backticks on either
            # side cannot pair into a code span around it.
            ("Example ``\n<!-- Utilize hidden. -->\nLiteral `.\n", "doc.md", []),
            ("Example ``\n<!--\nUtilize hidden.\n-->\nLiteral `.\n", "doc.md", []),
            ("Example ``\n~~~\ncode\n~~~\n<!-- Utilize hidden. -->\nLiteral ``.\n", "doc.md", []),
            ("/-- Example ``\n<!-- Utilize hidden. -->\nLiteral `. -/\ndef x := 1\n", "a.lean", []),
            # An inline comment cannot run past its paragraph.
            ("Text <!-- a\n\nWe utilize text. -->\n", "doc.md", [(3, "W1")]),
            ("Text <!-- Utilize hidden.\nstill hidden --> We utilize text.\n", "doc.md",
             [(2, "W1")]),
            # Text after a comment block is checked on its own, as GitHub ends the block there.
            ("<!-- a --> We utilize text.\nNext line.\n", "doc.md", [(1, "W1")]),
        ]
        for text, path, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text, path), expected)

    def test_tag_lines_keep_trailing_characters(self) -> None:
        # A no-break space after the tag keeps the line a table row.
        text = "| A |\n| - |\n<span>\u00a0\nvalue | Utilize overflow.\n"
        self.assertEqual(located(text), [])

    def test_tag_names_fold_case_in_ascii_only(self) -> None:
        for tag in ("<\u0130>", "<span \u212a=x>"):
            with self.subTest(tag=tag):
                self.assertEqual(located(f"{tag}\n~~~\nUtilize code.\n~~~\n"), [])

    def test_comments_and_code_spans_share_one_scan(self) -> None:
        # The first opener wins, so a backtick inside a comment opens no code span.
        cases = [
            ("Intro <!-- ` --> <!-- ` --> Utilize text. `.\nUtilize more.\n",
             [(1, "W1"), (2, "W1")]),
            ("Intro <!-- ` --> and <!-- Utilize hidden. --> then `.\nUtilize more.\n",
             [(2, "W1")]),
            ("> Intro <!-- `\nUtilize hidden. --> continuation\n"
             "> and <!-- Utilize hidden. --> end `.\n> Utilize more.\n", [(4, "W1")]),
            ("| A |\n| - |\n| x <!-- ` --> <!-- ` --> Utilize text. ` |\n", [(3, "W1")]),
            # A `-->` inside a code span still ends a comment that opened before the span.
            ("Intro <!-- x `--> Utilize text. ` <!-- y --> Utilize more.\n",
             [(1, "W1"), (1, "W1")]),
            ("Intro \\<!-- Utilize text. --> Utilize more.\n", [(1, "W1"), (1, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_raw_html_text_has_no_code_spans(self) -> None:
        # Text after a comment block or inside an HTML block is raw HTML, where backticks and
        # backslashes are literal.
        cases = [
            ("<!-- a\n--> `Utilize text.`\nUtilize more.\n", [(2, "W1"), (3, "W1")]),
            ("<!-- a --> `Utilize text.`\nUtilize more.\n", [(1, "W1"), (2, "W1")]),
            ("<div>\n<!-- a --> `Utilize text.`\n</div>\n\nUtilize more.\n",
             [(2, "W1"), (5, "W1")]),
            ("<details>\n\\<!-- Utilize hidden. -->\nUtilize text.\n</details>\n", [(3, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_comment_inside_the_licence_heading_is_removed(self) -> None:
        for text in ("Li<!-- note -->cense\n---\n\nWe utilize terms.\n\nOther\n---\n\n"
                     "We utilize text.\n",
                     "# Li<!-- note -->cense\n\nWe utilize terms.\n\n# Other\n\n"
                     "We utilize text.\n"):
            with self.subTest(text=text):
                self.assertEqual([rule for _, rule in located(text)], ["W1"])
                self.assertNotIn("terms", [block.text for block in WRITING.file_blocks(
                    "doc.md", text)])

    def test_declarations_hide_text_up_to_their_first_angle_bracket(self) -> None:
        # GitHub's HTML parser reads `<?`, `<!X` and `<![CDATA[` as a comment that ends at the
        # first `>`, and shows the rest of the HTML block.
        cases = [
            ("<? begins\n<!-- a -->\nUtilize text.\n?>\nUtilize more.\n",
             [(3, "W1"), (5, "W1")]),
            ("<![CDATA[\n<!-- a -->\nUtilize text.\n]]>\nUtilize more.\n",
             [(3, "W1"), (5, "W1")]),
            ("<?php Utilize hidden. ?>\nUtilize text.\n", [(2, "W1")]),
            ("<!DOCTYPE html>\nUtilize text.\n", [(2, "W1")]),
            ("<!ELEMENT x\nUtilize hidden.\n>\nUtilize text.\n", [(4, "W1")]),
            # The block runs past a blank line to its closing text.
            ("<? x\n\nUtilize hidden. ?>\n\nUtilize text.\n", [(5, "W1")]),
            ("Text\n<? x > Utilize text.\n\nUtilize more.\n", [(2, "W1"), (4, "W1")]),
            ("> <? x\nUtilize text.\n", [(2, "W1")]),
            # A comment that is already open hides the declaration's opener.
            ("> <!-- open\n\n<? Utilize hidden. --> Utilize text. ?>\n\nUtilize more.\n",
             [(3, "W1"), (5, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_comment_open_where_its_html_block_ends_hides_later_text(self) -> None:
        # A blank line ends the `<div>` block, and GitHub's comment runs on past it. The `-->`
        # in the paragraph is escaped, so it does not end the comment.
        cases = [
            ("<div>\n<!-- start\n\n--> okay\n~~~\nUtilize hidden.\n~~~\n", []),
            ("<div>\n<!-- a\nUtilize hidden. -->\nUtilize text.\n</div>\n", [(4, "W1")]),
            ("<? x <!-- y\nUtilize hidden. ?>\n-->\nUtilize text.\n", [(4, "W1")]),
            ("<pre>\nx\n</pre> <!-- open\n\nUtilize hidden.\n", []),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_headings_and_table_rows_end_a_stray_comment(self) -> None:
        # GitHub's comment ends at the raw `-->` of the first inline comment in a heading or a
        # table row, and a hidden heading starts no licence section.
        cases = [
            ("> <!-- open\n\n# Heading <!-- x --> text\n\nUtilize text.\n", [(5, "W1")]),
            ("> <!-- open\n\n# License\n\n<!-- x -->\nUtilize text.\n", [(6, "W1")]),
            # The comment hides the word License, so no licence section starts.
            ("> <!-- open\n\n# License <!-- x --> \n\nWe utilize terms.\n\n# Other\n\n"
             "We utilize text.\n", [(5, "W1"), (9, "W1")]),
            ("> <!-- open\n\n| A <!-- x --> | B |\n| - | - |\n| Utilize a. | Utilize b. |\n",
             [(5, "W1"), (5, "W1")]),
            ("> <!-- open\n\n| A | B |\n| - | - |\n| Utilize hidden. | <!-- y --> Utilize a. |\n"
             "| Utilize b. | Utilize c. |\n", [(5, "W1"), (6, "W1"), (6, "W1")]),
            ("> <!-- open\n\nTitle <!-- x --> text\n---\n\nUtilize text.\n", [(6, "W1")]),
            # A paragraph in the licence section also ends the comment.
            ("# License\n\n> <!-- open\n\nterms <!-- x --> more terms\n\n# Other\n\n"
             "Utilize text.\n", [(9, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_text_after_a_closing_pre_tag_is_checked(self) -> None:
        cases = [
            ("<pre>literal</pre> Utilize text.\nUtilize more.\n", [(1, "W1"), (2, "W1")]),
            ("<pre>\nUtilize code.\n</pre> Utilize text.\n\nUtilize more.\n",
             [(3, "W1"), (5, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_an_attribute_value_can_spell_a_comment_opener(self) -> None:
        # GitHub's HTML parser reads a quoted attribute value to its closing quote, even across
        # lines, so a `<!--` inside it opens no comment.
        cases = [
            ("<details title='<!--'>\nUtilize text.\n</details>\n\nUtilize more.\n",
             [(2, "W1"), (5, "W1")]),
            ("<div title='<!--\ntext'>Utilize text.\n</div>\n\nUtilize more.\n",
             [(2, "W1"), (5, "W1")]),
            ("Intro <span title='<!--'>Utilize text.</span> <!-- x --> Utilize more.\n",
             [(1, "W1"), (1, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_comment_after_a_closing_text_stays_open_past_its_block(self) -> None:
        # cmark-gfm ends each HTML block at the line with its first closing text. A comment
        # that opens after that text on the same line stays open, and the fenced `-->` is
        # escaped, so GitHub's comment ends at the next raw `-->`.
        fenced = "~~~\n-->\n~~~\n\n<!-- close -->\nUtilize text.\n"
        cases = [
            ("<!-- one --> <!-- open\n" + fenced, [(7, "W1")]),
            ("<!-- one\n--> <!-- open\n" + fenced, [(8, "W1")]),
            ("<? one ?> <!-- open\n" + fenced, [(7, "W1")]),
            ("<? one\n?> <!-- open\n" + fenced, [(8, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_hidden_heading_tag_leaves_ordinary_text(self) -> None:
        # An open comment hides the heading's or table's opening tag. The text after the
        # comment's end is ordinary text, which is checked and starts no licence section.
        cases = [
            ("> <!-- open\n\n# Heading <!-- x --> License\n\nUtilize text.\n", [(5, "W1")]),
            ("> <!-- open\n\nHeading <!-- x --> License\n---\n\nUtilize text.\n", [(6, "W1")]),
            ("> <!-- open\n\n# Heading <!-- x --> Utilize text.\n", [(3, "W1")]),
            ("> <!-- open\n\nHeading <!-- x --> Utilize text.\n---\n", [(3, "W1")]),
            ("> <!-- open\n\nHead <!-- x --> Utilize text.\n:---:\nUtilize more.\n",
             [(3, "W1"), (5, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_link_titles_and_inline_tags_are_scanned_whole(self) -> None:
        # A link's title and an inline tag's attributes hold no comment or code span. Inside an
        # open comment, an inline tag is raw, so its `-->` ends the comment.
        cases = [
            ('[Useful](/reference "<!--") Utilize text <!-- x --> Utilize more.\n',
             [(1, "W1"), (1, "W1")]),
            ('[Useful](/reference "`") <!-- x --> Utilize text `.\n', [(1, "W1")]),
            ("Intro <span title='`'>Utilize text.</span> <!-- x --> Utilize more `.\n",
             [(1, "W1"), (1, "W1")]),
            ("> <!-- open\n\nBefore <span title='--> Utilize text.'>Utilize more.</span>\n\n"
             "Utilize last.\n", [(3, "W1"), (3, "W1"), (5, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_a_comment_also_ends_at_a_bang_closer(self) -> None:
        # HTML5 also ends a comment at `--!>`, which cmark-gfm emits as it is in raw HTML.
        cases = [
            ("<!-- x --!> Utilize text.\n\nUtilize more.\n", [(1, "W1"), (3, "W1")]),
            ("> <!-- open\n\n<div>\n--!> Utilize text.\n</div>\n\nUtilize more.\n",
             [(4, "W1"), (7, "W1")]),
            ("Intro <!-- x --!> Utilize text <!-- y --> Utilize more.\n",
             [(1, "W1"), (1, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_the_tag_filter_leaves_script_tags_as_text(self) -> None:
        # GitHub escapes `<script>` and similar tags, so the HTML parser opens no script
        # element and shows the text after cmark-gfm ends the block.
        text = "<script>\n</style> Utilize text.\nUtilize more.\n"
        self.assertEqual(located(text), [(2, "W1"), (3, "W1")])

    def test_ordered_markers_use_ascii_digits_and_their_value(self) -> None:
        cases = [
            # `01.` starts a list at 1, so it can interrupt a paragraph.
            ("Intro.\n01. ~~~\n    Utilize code.\n    ~~~\n\nWe utilize prose.\n", [(6, "W1")]),
            # Digits outside ASCII do not make a list marker.
            ("Intro.\n\u0661. ~~~\nWe utilize prose.\n\nWe utilize prose.\n", [(3, "W1"), (5, "W1")]),
            ("\u0661. ~~~\nWe utilize prose.\n", [(2, "W1")]),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(located(text), expected)

    def test_an_empty_heading_ends_the_licence_section(self) -> None:
        text = "# License\n\nWe utilize terms.\n\n#\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(7, "W1")])

    def test_a_repeated_licence_heading_starts_a_new_section(self) -> None:
        for boundary in ("## Nested\n", "~~~\ncode\n~~~\n"):
            text = f"# License\n\nLegal terms.\n{boundary}License\n===\n\nWe utilize terms.\n"
            with self.subTest(boundary=boundary):
                self.assertEqual(located(text), [])

    def test_front_matter_starts_at_the_margin(self) -> None:
        text = "    ---\nstatus: We utilize prose.\n\n---\n\nWe utilize prose.\n"
        self.assertEqual(located(text), [(2, "W1"), (6, "W1")])

    def test_an_indented_end_marker_does_not_end_a_generated_region(self) -> None:
        text = ("<!-- BEGIN AUTO:x -->\nUtilize text.\n    <!-- END AUTO:x -->\nUtilize text.\n"
                "<!-- END AUTO:x -->\n\nWe utilize prose.\n")
        self.assertEqual(located(text), [(7, "W1")])

    def test_visible_prose_after_comments_and_thematic_breaks(self) -> None:
        for text in ['<!-- comment --> We utilize prose.',
                     '---\nWe utilize prose.\n\n---', '#1431 utilizes prose.']:
            self.assertIn('W1', findings(text), text)
        self.assertEqual(findings('    Utilize example code.\n'), [])
        self.assertEqual(findings('---\nstatus: utilize metadata\n---\nClean prose.'), [])

    def test_literal_comment_markers_do_not_hide_prose(self) -> None:
        for text in ['The token `<!--` opens a comment.\nWe utilize prose.\n',
                     '```\n<!--\n```\nWe utilize prose.\n',
                     'The token `<!--` is code, as is `-->`.\nWe utilize prose.\n',
                     'The token `some <!--\ntext` is literal.\nWe utilize prose.\n',
                     'The text \\<!-- is literal.\nWe utilize prose.\n',
                     'The text \\<!-- utilizes a literal; --> stays visible.']:
            with self.subTest(text=text):
                self.assertIn('W1', findings(text))
        text = 'A clean line.\n    We utilize this paragraph continuation.\n'
        self.assertIn('W1', findings(text))

    def test_indented_list_continuations_remain_prose(self) -> None:
        for text in ['- Outer item.\n\n    - We utilize prose.\n',
                     '1. Outer item.\n\n    1. We utilize prose.\n',
                     '- Outer item.\n\n    We utilize prose.\n']:
            with self.subTest(text=text):
                self.assertIn('W1', findings(text))

    def test_lean_comment_indentation_does_not_hide_prose(self) -> None:
        cases = [('a.lean', '/-!\n    We utilize prose.\n    Next line.\n-/\n', 2),
                 ('a.lean', '/-- First line.\n\n        We utilize prose.\n-/\n', 3),
                 ('a.lean', '/-\n    We utilize prose.\n-/\n', 2),
                 ('a.lean', '    -- We utilize prose.\n', 1),
                 ('a.lean', '/-!\n\n    ```lean\n    Utilize exempt code.\n    ```\n\n'
                            '    We utilize prose.\n-/\n', 7)]
        for path, text, expected_line in cases:
            with self.subTest(text=text):
                found = WRITING.check_blocks(WRITING.file_blocks(path, text))
                self.assertEqual([f.line for f in found if f.rule == 'W1'], [expected_line])
        self.assertEqual(findings('    Utilize exempt code.\n', 'a.md'), [])

    def test_raw_lean_strings_do_not_create_comments(self) -> None:
        for value in ['r#"a " -- utilize fake comment"#', 'r"a\\"']:
            text = f'def s := {value}\n-- We utilize prose.\n'
            found = WRITING.check_blocks(WRITING.file_blocks('A.lean', text))
            self.assertEqual([(f.line, f.rule) for f in found], [(2, 'W1')])

    def test_escaped_newlines_in_lean_strings_keep_comment_locations(self) -> None:
        text = 'def s := "a\\\nb"\n-- We utilize prose.\n'
        found = WRITING.check_blocks(WRITING.file_blocks('A.lean', text))
        self.assertEqual([(f.line, f.rule) for f in found], [(3, 'W1')])


    def test_wrapped_phrasal_and_history_terms_remain_visible(self) -> None:
        self.assertIn('W6', findings('Carry\nout the test.'))
        self.assertIn('C3', findings('The lemma is no\nlonger needed.', 'docs/agents/page.md'))

    def test_wrapped_straight_quotes_are_one_exempt_element(self) -> None:
        text = ('"essentially\nsurjective". Review their meaning. Do not delete them as '
                'isolated words. "Negligible" retains its technical meaning.')
        self.assertEqual(findings(text), [])
        text = 'The text "utilize quoted\nwords; ignored" is literal.\nWe utilize prose.'
        found = WRITING.check_blocks(WRITING.file_blocks('page.md', text))
        self.assertEqual([f.line for f in found if f.rule == 'W1'], [3])

    def test_annotations_are_capped_and_spread_across_files(self) -> None:
        found = [WRITING.Finding(name, line, "W1", "message", "excerpt")
                 for name in ("a.md", "b.md", "c.md") for line in range(1, 6)]
        with tempfile.TemporaryDirectory() as directory:
            summary = Path(directory) / "summary.md"
            with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
                    mock.patch("sys.stdout", io.StringIO()) as output:
                WRITING.report(found, True, True)
            text = summary.read_text()
        annotations = [line for line in output.getvalue().splitlines()
                       if line.startswith("::warning")]
        self.assertEqual(len(annotations), WRITING.ANNOTATION_LIMIT)
        self.assertEqual([line.split(",")[0] for line in annotations[:3]],
                         ["::warning file=a.md", "::warning file=b.md", "::warning file=c.md"])
        self.assertIn("5 suggestion(s) are not annotated. The job summary lists 15 of the 15",
                      output.getvalue())
        self.assertEqual(text.count("[W1]"), 15)
        self.assertIn("c.md:5: [W1]", text)

    def test_summary_escapes_html(self) -> None:
        item = WRITING.Finding("a.md", 1, "W1", "message", "<script>")
        with tempfile.TemporaryDirectory() as directory:
            summary = Path(directory) / "summary.md"
            with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
                    mock.patch("sys.stdout", io.StringIO()):
                WRITING.report([item], True, True)
            self.assertNotIn("<script>", summary.read_text())

    def test_job_summary_is_capped(self) -> None:
        found = [WRITING.Finding("a.md", line, "W1", "message", "excerpt")
                 for line in range(1, 101)]
        limit = 2000
        text, listed = WRITING.job_summary(found, "summary", limit=limit)
        self.assertEqual(text.count("[W1]"), listed)
        self.assertTrue(0 < listed < 100)
        self.assertIn(f"{100 - listed} more suggestion(s) are not listed.", text)
        body = text[text.index("<pre>") + 5:text.index("</pre>")]
        self.assertLessEqual(len(body.encode()), limit)
        self.assertNotIn("not listed", WRITING.job_summary(found[:3], "summary")[0])

    def test_annotation_properties_are_escaped(self) -> None:
        item = WRITING.Finding('a%,line=9::b.md', 2, 'W1', 'message', 'excerpt')
        with mock.patch('sys.stdout', io.StringIO()) as output:
            WRITING.report([item], True, True)
        self.assertIn('file=a%25%2Cline=9%3A%3Ab.md,line=2,', output.getvalue())


class ChangedFileRegressionTests(unittest.TestCase):
    def setUp(self) -> None:
        super().setUp()
        environment = {key: value for key, value in os.environ.items() if not key.startswith('GIT_')}
        environment.update(GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull,
                           GIT_CONFIG_SYSTEM=os.devnull)
        patcher = mock.patch.dict(os.environ, environment, clear=True)
        patcher.start(); self.addCleanup(patcher.stop)
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        patcher = mock.patch.object(WRITING, 'ROOT', self.root)
        patcher.start(); self.addCleanup(patcher.stop)
        self.git('init', '-q', '-b', 'main', '--template=')
        self.git('config', 'user.email', 'test@example.org')
        self.git('config', 'user.name', 'Test')
        self.git('config', 'commit.gpgsign', 'false')
        self.git('config', 'core.hooksPath', os.devnull)
        self.git('commit', '-q', '--allow-empty', '-m', 'base')
        self.git('checkout', '-q', '-b', 'topic')

    def git(self, *args: str) -> None:
        subprocess.run(['git', *args], cwd=self.root, check=True, capture_output=True)

    def test_git_settings_and_quoted_paths_do_not_hide_changes(self) -> None:
        names = ['page.md', 'space name.md', 'café.md', 'quote"name.md', 'back\\slash.md',
                 'line\nbreak.md', ':(glob)nothing.md', ':(literal)foo.md', 'a[1].md', 'a*.md']
        for name in names:
            (self.root / name).write_text('Good line.\nWe utilize the second line.\n')
        self.git('add', '.')
        for option in ['diff.noprefix', 'diff.mnemonicPrefix', 'core.quotePath']:
            for value in ['true', 'false']:
                with self.subTest(option=option, value=value):
                    self.git('config', option, value)
                    found = WRITING.check_blocks(WRITING.changed_blocks('main'))
                    self.assertEqual({f.path for f in found if f.rule == 'W1'}, set(names))
                    self.assertEqual({f.line for f in found if f.rule == 'W1'}, {2})

    def test_renames_check_only_edited_prose(self) -> None:
        old, new = 'old café.md', 'new name.md'
        text = 'We utilize unchanged prose.\n\nA clean line.\n'
        (self.root/old).write_text(text)
        self.git('add', '.')
        self.git('commit', '-q', '-m', 'base prose')
        self.git('branch', '-f', 'main', 'HEAD')
        self.git('mv', old, new)
        (self.root/new).write_text(text + '\nWe utilize changed prose.\n')
        self.git('add', '.')
        found = WRITING.check_blocks(WRITING.changed_blocks('main'))
        self.assertEqual([(f.path, f.line) for f in found if f.rule == 'W1'], [(new, 5)])

    def test_inter_hunk_context_does_not_add_unchanged_paragraphs(self) -> None:
        path = self.root / 'page.md'
        text = 'Top source.\n\nUnchanged text; preserved.\n\nBottom source.\n'
        path.write_text(text)
        self.git('add', '.')
        self.git('commit', '-q', '-m', 'base prose')
        self.git('branch', '-f', 'main', 'HEAD')
        path.write_text(text.replace('Top source', 'Top revised')
                       .replace('Bottom source', 'Bottom revised'))
        self.git('config', 'diff.interHunkContext', '5')
        self.assertEqual(WRITING.added_lines('main')['page.md'], {1, 5})
        found = WRITING.check_blocks(WRITING.changed_blocks('main'))
        self.assertNotIn('W1', [f.rule for f in found])

    def test_non_utf8_and_dangling_symlinks_are_advisory(self) -> None:
        (self.root / 'invalid.md').write_bytes(b'Caf\xe9; text.\n')
        (self.root / 'dangling.md').symlink_to('missing-target')
        (self.root / 'good.md').write_text('We utilize prose.\n')
        self.git('add', '.')
        with mock.patch('sys.stdout', io.StringIO()) as output:
            self.assertEqual(WRITING.main(['check-writing.py', '--base', 'main']), 0)
        self.assertIn('not UTF-8', output.getvalue())
        self.assertIn('symlink', output.getvalue())
        self.assertIn('W1', output.getvalue())
        self.assertNotIn('No writing suggestions', output.getvalue())
        with mock.patch('sys.stdout', io.StringIO()) as output:
            self.assertEqual(WRITING.main(['check-writing.py', str(self.root/'invalid.md')]), 0)
        self.assertIn('not UTF-8', output.getvalue())

    def test_changed_symlink_does_not_borrow_target_line_numbers(self) -> None:
        target = self.root / 'target.md'
        target.write_text('Clean prose.\n\nWe utilize later prose.\n')
        (self.root / 'link.md').symlink_to('target.md')
        self.git('add', '.')
        with mock.patch('sys.stdout', io.StringIO()) as output:
            self.assertEqual(WRITING.main(['check-writing.py', '--base', 'main']), 0)
        self.assertIn('link.md:1: [Input]', output.getvalue())
        self.assertNotIn('link.md:3:', output.getvalue())
        self.assertIn('target.md:3: [W1]', output.getvalue())

    def test_invalid_byte_stdin_has_an_input_diagnostic(self) -> None:
        environment = dict(os.environ, PYTHONIOENCODING='utf-8:surrogateescape')
        result = subprocess.run([sys.executable, WRITING.__file__, '--stdin', 'body'],
                                input=b'\xff\n', capture_output=True, env=environment)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'not UTF-8', result.stdout)
        self.assertNotIn(b'No writing suggestions', result.stdout)

    def test_missing_base_and_broken_configuration_are_errors(self) -> None:
        with mock.patch('sys.stderr', io.StringIO()) as error:
            with self.assertRaises(SystemExit) as result:
                WRITING.main(['check-writing.py', '--base', 'missing-base'])
        self.assertEqual(result.exception.code, 2)
        self.assertIn('git failed', error.getvalue())
        with mock.patch('sys.stderr', io.StringIO()), mock.patch('sys.stdin', io.StringIO('')):
            with self.assertRaises(SystemExit) as result:
                WRITING.main(['check-writing.py', '--stdin', 'body', '--vocabulary',
                              str(self.root/'missing-vocabulary')])
        self.assertEqual(result.exception.code, 2)

    def test_inter_hunk_context_does_not_include_unchanged_prose(self) -> None:
        original = "First line.\n\nUnchanged prose; outside the changes.\n\nLast line.\n"
        (self.root / "page.md").write_text(original, encoding="utf-8")
        self.git("add", ".")
        self.git("commit", "-q", "-m", "base prose")
        self.git("branch", "-f", "main", "HEAD")
        revised = original.replace("First line.", "First changed line.").replace("Last line.", "Last changed line.")
        (self.root / "page.md").write_text(revised, encoding="utf-8")
        self.git("config", "diff.interHunkContext", "50")
        self.assertEqual(WRITING.added_lines("main"), {"page.md": {1, 5}})
        self.assertEqual(WRITING.check_blocks(WRITING.changed_blocks("main")), [])

    def test_missing_regular_files_directories_and_permissions_are_errors(self) -> None:
        for path in [self.root / "missing.md", self.root]:
            with self.subTest(path=path), mock.patch("sys.stderr", io.StringIO()):
                with self.assertRaises(SystemExit) as result:
                    WRITING.main(["check-writing.py", str(path)])
                self.assertEqual(result.exception.code, 2)
        source = self.root / "permission.md"
        source.write_text("Clean prose.\n", encoding="utf-8")
        with mock.patch.object(Path, "read_text", side_effect=PermissionError("access denied")):
            with mock.patch("sys.stderr", io.StringIO()) as error:
                with self.assertRaises(SystemExit) as result:
                    WRITING.main(["check-writing.py", str(source)])
        self.assertEqual(result.exception.code, 2)
        self.assertIn("access denied", error.getvalue())

    def test_non_utf8_and_unsupported_symlinks_are_advisory(self) -> None:
        (self.root / 'invalid.md').write_bytes(b'Caf\xe9; text.\n')
        (self.root / 'dangling.md').symlink_to('missing-target')
        (self.root / "directory.md").symlink_to(".", target_is_directory=True)
        (self.root / "loop.md").symlink_to("loop.md")
        (self.root / 'good.md').write_text('We utilize prose.\n')
        self.git('add', '.')
        with mock.patch('sys.stdout', io.StringIO()) as output:
            self.assertEqual(WRITING.main(['check-writing.py', '--base', 'main']), 0)
        self.assertIn('not UTF-8', output.getvalue())
        self.assertIn('symlink', output.getvalue().lower())
        self.assertEqual(output.getvalue().count("[Input]"), 4)
        self.assertIn('W1', output.getvalue())
        self.assertNotIn('No writing suggestions.', output.getvalue())
        with mock.patch('sys.stdout', io.StringIO()) as output:
            self.assertEqual(WRITING.main(['check-writing.py', str(self.root/'invalid.md')]), 0)
        self.assertIn('not UTF-8', output.getvalue())
        for name in ["directory.md", "loop.md"]:
            with self.subTest(name=name), mock.patch("sys.stdout", io.StringIO()) as output:
                self.assertEqual(WRITING.main(["check-writing.py", str(self.root / name)]), 0)
                self.assertIn("[Input]", output.getvalue())

    def test_valid_symlink_target_is_not_treated_as_changed_prose(self) -> None:
        (self.root / "target.txt").write_text("First line.\n\nTarget prose; on a later line.\n", encoding="utf-8")
        link = self.root / "alias.md"
        link.symlink_to("target.txt")
        self.git("add", ".")
        for arguments in [["--base", "main"], [str(link)]]:
            with self.subTest(arguments=arguments), mock.patch("sys.stdout", io.StringIO()) as output:
                self.assertEqual(WRITING.main(["check-writing.py", *arguments]), 0)
                self.assertIn("[Input]", output.getvalue())
                self.assertIn("This source is a symlink.", output.getvalue())
                self.assertNotIn("[W1]", output.getvalue())
                self.assertNotIn("No writing", output.getvalue())

    def test_directory_and_loop_symlinks_are_advisory(self) -> None:
        (self.root / 'directory').mkdir()
        (self.root / 'directory.md').symlink_to('directory', target_is_directory=True)
        (self.root / 'loop.md').symlink_to('loop.md')
        self.git('add', '.')
        diagnostics = []
        self.assertEqual(WRITING.changed_blocks('main', diagnostics), [])
        self.assertEqual({item.path for item in diagnostics}, {'directory.md', 'loop.md'})
        self.assertEqual({item.rule for item in diagnostics}, {'Input'})
        with mock.patch('sys.stdout', io.StringIO()):
            self.assertEqual(WRITING.main(['check-writing.py', '--base', 'main']), 0)

    def test_symlink_diff_lines_do_not_describe_target_prose(self) -> None:
        with tempfile.TemporaryDirectory() as outside:
            target = Path(outside) / 'target.md'
            target.write_text('First line.\n\nWe utilize later prose.\n')
            (self.root / 'link.md').symlink_to(target)
            self.git('add', '.')
            diagnostics = []
            self.assertEqual(WRITING.changed_blocks('main', diagnostics), [])
            self.assertEqual([(item.path, item.rule) for item in diagnostics], [('link.md', 'Input')])
            self.assertNotIn('utilize', diagnostics[0].excerpt)

    def test_interhunk_context_does_not_add_unchanged_paragraphs(self) -> None:
        path = self.root / 'page.md'
        path.write_text('First paragraph.\n\nWe utilize unchanged prose.\n\nLast paragraph.\n')
        self.git('add', '.')
        self.git('commit', '-q', '-m', 'base prose')
        self.git('branch', '-f', 'main', 'HEAD')
        path.write_text('Changed first paragraph.\n\nWe utilize unchanged prose.\n\nChanged last paragraph.\n')
        self.git('config', 'diff.interHunkContext', '100')
        found = WRITING.check_blocks(WRITING.changed_blocks('main'))
        self.assertFalse([item for item in found if item.rule == 'W1'])


if __name__ == "__main__":
    unittest.main()
