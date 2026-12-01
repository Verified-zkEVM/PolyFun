#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Regression tests for ``check-kernel-bypass.py``."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parent


def load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


CHECKER = load("check_kernel_bypass", "check-kernel-bypass.py")
DOWNSTREAM = load("polyfun_scripts", "polyfun_scripts.py")


def tokens(source: str) -> list[tuple[int, int, str]]:
    return [(f.line, f.column, f.token) for f in CHECKER.scan("F.lean", source)]


class ScanTests(unittest.TestCase):
    def test_option_set_to_true_is_found(self) -> None:
        source = """open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  addDecl <| .thmDecl { name := `bogus, levelParams := [], type := mkConst ``False,
                        value := mkConst ``True.intro }
"""
        self.assertEqual(tokens(source), [(2, 17, "skipKernelTC")])

    def test_every_spelling_of_setting_the_option_is_found(self) -> None:
        for line in ("def o (opts : Options) := opts.setBool `debug.skipKernelTC true",
                     "def o (opts : Options) := debug.skipKernelTC.set opts true",
                     "def o (opts : Options) := opts.setBool `debug.skipKernelTC b",
                     "set_option debug.skipKernelTC\n  true in"):
            with self.subTest(line=line):
                self.assertEqual([t for _, _, t in tokens(line)], ["skipKernelTC"])

    def test_forcing_the_check_on_is_allowed(self) -> None:
        source = """set_option debug.skipKernelTC false in
def o (opts : Options) := (Elab.async.set opts false).setBool `debug.skipKernelTC false
"""
        self.assertEqual(tokens(source), [])

    def test_unchecked_entry_points_are_found(self) -> None:
        source = """def a (env : Environment) (d : Declaration) := env.addDeclWithoutChecking d
def b (env : Kernel.Environment) (d : Declaration) :=
  Kernel.Environment.addDeclCore env 0 0 d none (doCheck := false)
@[extern "lean_add_decl_without_checking"]
opaque c (env : Environment) (d : @& Declaration) : Except Exception Environment
"""
        self.assertEqual(tokens(source), [(1, 51, "addDeclWithoutChecking"),
                                          (3, 21, "addDeclCore"),
                                          (4, 10, "lean_add_decl")])

    def test_comments_and_doc_comments_are_skipped(self) -> None:
        source = """-- set_option debug.skipKernelTC true
/-- Never call `addDeclCore` with `doCheck := false`. /- nested `addDeclWithoutChecking` -/ -/
/-! `lean_add_decl` is the C function behind both. -/
def x := 1 -- skipKernelTC true
"""
        self.assertEqual(tokens(source), [])

    def test_string_literals_are_not_skipped(self) -> None:
        self.assertEqual([t for _, _, t in tokens('def n := Name.mkSimple "skipKernelTC"')],
                         ["skipKernelTC"])

    def test_longer_identifiers_do_not_match(self) -> None:
        source = "def skipKernelTCs := 1\ndef addDeclCore' := 2\ndef myaddDeclCore := 3\n"
        self.assertEqual(tokens(source), [])


class ProjectCase(unittest.TestCase):
    """Helpers that build a Git project in a temporary directory."""

    def project(self, files: dict[str, str]) -> Path:
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        for path, text in files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text, encoding="utf-8")
        subprocess.run(["git", "-C", str(root), "add", "."], check=True)
        return root

    def run_main(self, root: Path, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = CHECKER.main(["check-kernel-bypass.py", *args], root)
        return status, out.getvalue(), err.getvalue()


class MainTests(ProjectCase):
    def test_clean_project_passes(self) -> None:
        root = self.project({"A.lean": "set_option debug.skipKernelTC false in\ndef a := 1\n"})
        self.assertEqual(self.run_main(root)[0], 0)

    def test_bypass_fails_with_its_position(self) -> None:
        root = self.project({"A.lean": "def a := 1\n",
                             "B/C.lean": "set_option debug.skipKernelTC true\n"})
        status, _, err = self.run_main(root)
        self.assertEqual(status, 1)
        self.assertIn("B/C.lean:1:17: `skipKernelTC`", err)

    def test_untracked_files_are_ignored(self) -> None:
        root = self.project({"A.lean": "def a := 1\n"})
        (root / "Untracked.lean").write_text("set_option debug.skipKernelTC true\n")
        self.assertEqual(self.run_main(root)[0], 0)

    def test_allowed_file_passes_and_is_reported(self) -> None:
        root = self.project({"T.lean": "set_option debug.skipKernelTC true in\n"})
        status, out, _ = self.run_main(root, "--allow", "T.lean")
        self.assertEqual(status, 0)
        self.assertIn("allowed: T.lean:1:17", out)

    def test_allowing_a_clean_file_fails(self) -> None:
        root = self.project({"T.lean": "def t := 1\n"})
        status, _, err = self.run_main(root, "--allow", "T.lean")
        self.assertEqual(status, 1)
        self.assertIn("T.lean is allowed but uses no bypass route", err)

    def test_allowing_an_untracked_file_is_an_error(self) -> None:
        root = self.project({"T.lean": "def t := 1\n"})
        with self.assertRaises(ValueError):
            self.run_main(root, "--allow", "Missing.lean")


class DownstreamTests(ProjectCase):
    """`polyfun_scripts.py` runs the checker on the files of a project that pins PolyFun."""

    def pinning(self, rev: str, files: dict[str, str]) -> Path:
        manifest = {"packagesDir": ".lake/packages", "packages": [{"name": "PolyFun", "rev": rev}]}
        return self.project({"lake-manifest.json": json.dumps(manifest), **files})

    def head(self) -> str:
        return subprocess.run(["git", "-C", str(SCRIPTS.parent), "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=True).stdout.strip()

    def test_the_pinned_revision_checks_the_project_files(self) -> None:
        root = self.pinning(self.head(), {"D.lean": "set_option debug.skipKernelTC true\n"})
        with mock.patch.dict(sys.modules):
            sys.modules.pop("check_kernel_bypass", None)
            checker = DOWNSTREAM.kernel_bypass_checker(root)
            self.assertIsNot(checker, CHECKER)
            err = io.StringIO()
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
                status = checker.main(["check-kernel-bypass.py"], root)
        self.assertEqual(status, 1)
        self.assertIn("D.lean:1:17", err.getvalue())

    def test_another_revision_is_refused(self) -> None:
        root = self.pinning("0" * 40, {"D.lean": "def d := 1\n"})
        with mock.patch.dict(sys.modules):
            sys.modules.pop("check_kernel_bypass", None)
            with self.assertRaises(DOWNSTREAM.PinError):
                DOWNSTREAM.kernel_bypass_checker(root)


if __name__ == "__main__":
    unittest.main()
