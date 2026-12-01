"""Run PolyFun's shared Python scripts from a project that depends on PolyFun.

VCVio and ArkLib run PolyFun's writing checker (`check-writing.py`), kernel-bypass checker
(`check-kernel-bypass.py`) and Lean comment scanner (`lean_lexer.py`) from their copy of
PolyFun, which Lake checks out under `.lake/packages/PolyFun` at the revision that their
`lake-manifest.json` pins. `lake build` and `lake env true` fetch that copy. In CI, the action
in `.github/actions/scripts` checks out only PolyFun's `scripts` directory there, so the scripts
need no Lean toolchain.

A project puts this directory on `sys.path` and calls `writing_checker(root)`, which checks that
the copy is at the pinned revision and reads the project's `scripts/check-writing.toml`. For the
kernel-bypass checker it calls `kernel_bypass_checker(root)`, which checks the pin in the same
way, and then the returned module's `main(argv, root)`.
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from types import ModuleType
from typing import Callable

SCRIPTS = Path(__file__).resolve().parent
FETCH = "Run `lake env true` to fetch the PolyFun revision that lake-manifest.json pins."


class PinError(ValueError):
    """This copy of PolyFun is not at the revision that the project pins."""


def pinned_revision(root: Path) -> str:
    """Return the PolyFun revision that the project at `root` pins in `lake-manifest.json`."""
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    package = next((item for item in manifest.get("packages", [])
                    if item.get("name") == "PolyFun"), None)
    if package is None or not isinstance(package.get("rev"), str):
        raise PinError(f"{root / 'lake-manifest.json'} pins no PolyFun revision")
    return package["rev"]


def check_pin(root: Path) -> None:
    """Fail unless this copy of PolyFun is at the revision that the project at `root` pins."""
    rev = pinned_revision(root)
    checkout = SCRIPTS.parent
    head = subprocess.run(["git", "-C", str(checkout), "rev-parse", "HEAD"],
                          capture_output=True, text=True, check=False)
    if head.returncode != 0:
        raise PinError(f"{checkout} is not a Git checkout: {head.stderr.strip()}. {FETCH}")
    if head.stdout.strip() != rev:
        raise PinError(f"{checkout} is at {head.stdout.strip()}, but lake-manifest.json pins "
                       f"{rev}. {FETCH}")


def load(root: Path, name: str, filename: str) -> tuple[ModuleType, bool]:
    """Load `filename` from this directory as module `name`, after checking that this copy of
    PolyFun is at the revision that the project at `root` pins. Also return whether this call
    loaded it, rather than an earlier one."""
    module = sys.modules.get(name)
    if module is not None:
        return module, False
    check_pin(root)
    if str(SCRIPTS) not in sys.path:
        sys.path.insert(0, str(SCRIPTS))
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module, True


def writing_checker(root: Path) -> ModuleType:
    """Load the writing checker with the settings of the project at `root`."""
    module, loaded = load(root, "check_writing", "check-writing.py")
    if loaded:
        module.configure(root)
    return module


def kernel_bypass_checker(root: Path) -> ModuleType:
    """Load the kernel-bypass checker for the project at `root`."""
    return load(root, "check_kernel_bypass", "check-kernel-bypass.py")[0]


def run(main: Callable[[], int]) -> None:
    """Exit with the status of `main`, or with status 2 and a message when PolyFun's copy is
    stale or the settings are broken."""
    try:
        status = main()
    except (ValueError, OSError) as error:
        print(f"{Path(sys.argv[0]).name}: {error}", file=sys.stderr)
        sys.exit(2)
    sys.exit(status)
