"""Build the selected downstream checkout at its original pins or at a candidate commit."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib


def run(directory, *args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=directory, check=True)


def manifest(directory):
    packages = json.loads((directory / "lake-manifest.json").read_text())["packages"]
    return {p["name"].strip("«»"): p for p in packages}


def repin_stable(directory, provider, sha):
    url = f"https://github.com/Verified-zkEVM/{provider}"
    if provider == "PolyFun":
        path = directory / "lakefile.lean"
        pattern = rf'(^require PolyFun from git\s+"{re.escape(url)}"\s+@\s+")[0-9a-f]{{40}}"'
    else:
        path = directory / "lakefile.toml"
        config = tomllib.loads(path.read_text())
        req, = [r for r in config["require"] if r["name"] == provider]
        if req.get("git") != url:
            raise ValueError(f"expected {provider} to come from {url}")
        pattern = rf'(^name = "VCVio"\s+git = "{re.escape(url)}"\s+rev = ")[0-9a-f]{{40}}"'
    contents, count = re.subn(pattern, lambda m: m[1] + sha + '"', path.read_text(), flags=re.M)
    if count != 1:
        raise ValueError(f"expected one full revision for {provider} in {path}")
    path.write_text(contents)
    run(directory, "lake", "update", "--keep-toolchain", provider)

    if provider == "PolyFun":
        # These Interop packages share the stable package directory and inherit its pin.
        for config in (directory / "Interop").glob("*/lakefile.toml"):
            packages = tomllib.loads(config.read_text()).get("packagesDir", ".lake/packages")
            if (config.parent / packages).resolve() == (directory / ".lake/packages").resolve():
                run(config.parent, "lake", "update", "--keep-toolchain", "VCVio")
        run(directory, "python3", "VCVioFrontier/scripts/check-pins.py", "--root-only")


def summary(message):
    print(message, flush=True)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as stream:
        print(message, file=stream)


def build():
    provider, sha, package = (os.environ[k] for k in ("PROVIDER", "CANDIDATE", "PACKAGE"))
    original = os.environ["ORIGINAL"] == "true"
    frontier = package == "VCVioFrontier"
    root = Path("consumer")
    directory = root / package if frontier else root
    before = manifest(directory)
    if not original:
        if frontier:
            run(directory, "python3", "scripts/check-pins.py", "--sync-from", Path("provider").resolve(), sha)
        else:
            if (directory / "lean-toolchain").read_text().strip() != Path("provider/lean-toolchain").read_text().strip():
                raise ValueError("provider and stable consumer use different Lean toolchains")
            repin_stable(directory, provider, sha)
    after = manifest(directory)
    url = f"https://github.com/Verified-zkEVM/{provider}"
    expected = before[provider]["rev"] if original else sha
    if (after[provider].get("type"), after[provider].get("url"), after[provider].get("subDir"),
            after[provider].get("rev")) != ("git", url, None, expected):
        raise ValueError(f"{provider} did not resolve to {url} at {expected}")
    changes = [name for name in sorted(before.keys() | after.keys()) if before.get(name) != after.get(name)]
    allowed = {provider, "PolyFunFrontier", "cslib-frontier", "cslib", "mathlib"} if frontier else {provider}
    for name in changes:
        old, new = before.get(name, {}), after.get(name, {})
        summary(f"- {name}: `{old.get('rev')}` → `{new.get('rev')}`")
        if name not in allowed and (old.get("inherited") is False or new.get("inherited") is False):
            raise ValueError(f"unrelated direct dependency changed: {name}")
    summary(f"Resolved {provider} at `{expected}` for {package}.")
    run(directory, "lake", "exe", "cache", "get")
    if frontier:
        run(directory, "python3", "scripts/check-pins.py")
        run(directory, "lake", "build", "VCVioFrontier", "VCVioFrontierExamples")
    else:
        run(directory, "lake", "build")
    run(directory, "lake", "test")
    if frontier:
        for lib in ("VCVioFrontier", "VCVioFrontierExamples"):
            run(directory, "lake", "exe", "mk_all", "--lib", lib, "--module", "--check")
        # The consumer's workflow owns its sweep command and root selection.
        # Read the existing executable target while consumers migrate to PolyFun's tool.
        local_cli = re.search(r"^lean_exe axiomsweep where$", (root / "lakefile.lean").read_text(), re.M)
        tool = "axiomsweep" if local_cli else "polyfun-axiomsweep"
        run(directory, "lake", "exe", tool, "--root", "VCVioFrontier", "--root", "VCVioFrontierExamples", "--check")


if __name__ == "__main__":
    try:
        build()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        summary(f"Failed: `{error}`")
        sys.exit(1)
