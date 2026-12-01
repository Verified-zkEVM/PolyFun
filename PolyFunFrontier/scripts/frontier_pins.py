"""Compare a Lake package with a peer whose Git dependencies it inherits."""

import json
from pathlib import Path
import re
import subprocess


def entries(manifest):
    return {p["name"].strip("«»"): p for p in manifest["packages"]}


def peer_errors(locked, name, checkout, toolchain):
    """Read the peer's manifest at its locked checkout, including any package subdirectory."""
    entry = locked[name]
    head = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
    if head != entry["rev"]:
        return [f"{name} checkout is at {head}, expected {entry['rev']}"]
    peer = Path(checkout) / (entry.get("subDir") or ".")
    errors = []
    if (peer / "lean-toolchain").read_text().strip() != toolchain:
        errors.append(f"lean-toolchain differs from {name}")
    for dep, required in entries(json.loads((peer / "lake-manifest.json").read_text())).items():
        if required["type"] == "path":
            continue  # The enclosing package checks its local dependencies.
        actual = locked.get(dep, {})
        fields = ("type", "url", "subDir", "rev")
        if (required["type"] != "git" or not required.get("url")
                or not re.fullmatch(r"[0-9a-f]{40}", required.get("rev", ""))
                or any(actual.get(k) != required.get(k) for k in fields)):
            errors.append(f"{dep} must match the Git source and revision in {name}'s manifest")
    return errors
