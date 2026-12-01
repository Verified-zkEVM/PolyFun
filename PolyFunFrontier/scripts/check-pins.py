#!/usr/bin/env python3
"""Check PolyFunFrontier's local parent, Git revisions and toolchain (Python 3.11+)."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from frontier_pins import entries, peer_errors


PACKAGE = Path(__file__).resolve().parents[1]
SOURCES = {
    "cslib-frontier": "https://github.com/cslib-community/cslib-frontier",
    "cslib": "https://github.com/leanprover/cslib",
    "mathlib": "https://github.com/leanprover-community/mathlib4",
}


def check(package):
    config = tomllib.loads((package / "lakefile.toml").read_text())
    declared = {r["name"]: r for r in config["require"]}
    manifest = json.loads((package / "lake-manifest.json").read_text())
    locked = entries(manifest)
    parent = locked.get("PolyFun", {})
    errors = []
    if (declared.get("PolyFun", {}).get("path") != ".."
            or parent.get("type") != "path" or parent.get("dir") != ".."):
        errors.append("PolyFun must resolve to the enclosing package at ..")
    for name, url in SOURCES.items():
        req = declared.get(name, {})
        entry = locked.get(name, {})
        rev = req.get("rev", "")
        if (not re.fullmatch(r"[0-9a-f]{40}", rev) or req.get("git") != url
                or entry.get("type") != "git" or entry.get("url") != url or entry.get("subDir")
                or entry.get("rev") != rev or entry.get("inputRev") != rev):
            errors.append(f"{name} must resolve from {url} at its declared full revision")
    if errors:
        return errors
    checkout = package / manifest["packagesDir"] / "cslib-frontier"
    if not checkout.is_dir():
        raise FileNotFoundError(f"missing checkout {checkout}")
    toolchain = (package / "lean-toolchain").read_text().strip()
    return peer_errors(locked, "cslib-frontier", checkout, toolchain)


if __name__ == "__main__":
    try:
        errors = check(PACKAGE)
    except (FileNotFoundError, subprocess.CalledProcessError) as error:
        print(f"{error}. Run `lake exe cache get` inside PolyFunFrontier.", file=sys.stderr)
        sys.exit(2)
    if errors:
        sys.exit("\n".join(errors))
    print("PolyFunFrontier pins match cslib-frontier")
