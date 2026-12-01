#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Reject Lean code that adds declarations without the kernel checking them.

A declaration added with `debug.skipKernelTC` set, or through `addDeclWithoutChecking` or
`addDeclCore` with `doCheck := false`, enters the environment unchecked and depends on no
axiom. The axiom sweep therefore reports it as clean, even when it proves `False`. This checker
reads the source text of every tracked `.lean` file and fails when it finds one of these routes:

* `skipKernelTC`, unless the next word is `false` (`set_option debug.skipKernelTC false`, or
  ``opts.setBool `debug.skipKernelTC false``, which code uses to force the check back on);
* `addDeclWithoutChecking` or `addDeclCore`, whatever the arguments;
* `lean_add_decl`, the C function behind both, which an `@[extern]` declaration can name.

Comments and doc comments are skipped, so prose may name these routes. String literals are not
skipped. The check is textual: code that builds the option name at run time, or a kernel entry
point this list does not name, passes it. Only replaying the declarations through the kernel
(`leanchecker`) covers those.

PolyFun runs this from `scripts/validate.sh`. VCVio and ArkLib run it from their copy of
PolyFun through `polyfun_scripts.kernel_bypass_checker`, so it reads their own files. A file
that must use a route, such as a test of the option itself, is named with `--allow PATH`. An
allowed file that no longer uses a route is an error, so the list cannot go stale.

Exit codes: `0` when no file uses a route, `1` when one does, `2` for a usage or Git error.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_lexer import comments  # noqa: E402

IDENTIFIER = r"A-Za-z0-9_'!?"
ROUTES = re.compile(
    rf"(?<![{IDENTIFIER}])(skipKernelTC|addDeclWithoutChecking|addDeclCore)(?![{IDENTIFIER}])"
    r"|(lean_add_decl)"
)
FORCED_ON = re.compile(rf"\s+false(?![{IDENTIFIER}])")


@dataclass(frozen=True)
class Finding:
    """One use of a kernel-check bypass. Lines are 1-based and columns 0-based."""

    path: str
    line: int
    column: int
    token: str

    def __str__(self) -> str:
        return (f"{self.path}:{self.line}:{self.column}: `{self.token}` can add a declaration "
                "that the kernel never checks")


def mask_comments(source: str) -> str:
    """Replace every comment with spaces, keeping newlines so positions stay the same."""
    out = list(source)
    for comment in comments(source):
        for index in range(comment.start, comment.end):
            if out[index] != "\n":
                out[index] = " "
    return "".join(out)


def scan(path: str, source: str) -> list[Finding]:
    """Every use of a bypass route in `source`, outside comments."""
    code = mask_comments(source)
    findings = []
    for match in ROUTES.finditer(code):
        token = match.group(0)
        if token == "skipKernelTC" and FORCED_ON.match(code, match.end()):
            continue
        line = code.count("\n", 0, match.start()) + 1
        column = match.start() - (code.rfind("\n", 0, match.start()) + 1)
        findings.append(Finding(path, line, column, token))
    return findings


def tracked_lean_files(root: Path) -> list[str]:
    """The `.lean` files that Git tracks under `root`, relative to it."""
    result = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "--", "*.lean"],
                            capture_output=True, text=True, check=False)
    if result.returncode != 0:
        raise OSError(f"git ls-files failed in {root}: {result.stderr.strip()}")
    return sorted(path for path in result.stdout.split("\0") if path)


def main(argv: list[str], root: Path | None = None) -> int:
    """Check the project at `root` (by default the Git checkout that holds this script)."""
    parser = argparse.ArgumentParser(prog=Path(argv[0]).name, description=__doc__.split("\n")[0])
    parser.add_argument("--allow", action="append", default=[], metavar="PATH",
                        help="a tracked file, relative to the project root, that may use a route")
    args = parser.parse_args(argv[1:])
    if root is None:
        root = Path(__file__).resolve().parent.parent
    files = tracked_lean_files(root)
    allowed = set(args.allow)
    unknown = sorted(allowed - set(files))
    if unknown:
        raise ValueError(f"--allow names files that Git does not track: {', '.join(unknown)}")

    failures: list[Finding] = []
    used: set[str] = set()
    for path in files:
        source = (root / path).read_text(encoding="utf-8")
        for finding in scan(path, source):
            if path in allowed:
                used.add(path)
                print(f"allowed: {finding}")
            else:
                failures.append(finding)
    for finding in failures:
        print(f"error: {finding}", file=sys.stderr)
    stale = sorted(allowed - used)
    for path in stale:
        print(f"error: {path} is allowed but uses no bypass route; remove its --allow",
              file=sys.stderr)
    if failures or stale:
        print("Never set `debug.skipKernelTC` or call the kernel's unchecked entry points: the "
              "axiom sweep cannot see a declaration added that way.", file=sys.stderr)
        return 1
    where = " outside the allowed files" if allowed else ""
    print(f"No kernel-check bypass{where} in {len(files)} tracked Lean files.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except (ValueError, OSError) as error:
        print(f"{Path(sys.argv[0]).name}: {error}", file=sys.stderr)
        sys.exit(2)
