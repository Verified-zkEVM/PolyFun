"""Exercise the pin check against copies of the package files and the materialized peer."""

import json
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest


PINS = runpy.run_path(str(Path(__file__).with_name("check-pins.py")))


class FrontierPins(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            shutil.copyfile(PINS["PACKAGE"] / name, self.root / name)
        packages = self.root / ".lake/packages"
        packages.mkdir(parents=True)
        (packages / "cslib-frontier").symlink_to(PINS["PACKAGE"] / ".lake/packages/cslib-frontier")

    def test_lock(self):
        lock = self.root / "lake-manifest.json"
        original = lock.read_text()
        self.assertEqual(PINS["check"](self.root), [])
        for name, change in (("batteries", None), ("batteries", {"url": "other"}),
                             ("mathlib", {"rev": "bad"}), ("PolyFun", {"dir": "."})):
            with self.subTest(name=name, change=change):
                manifest = json.loads(original)
                entry = next(p for p in manifest["packages"] if p["name"] == name)
                if change is None:
                    manifest["packages"].remove(entry)
                else:
                    entry.update(change)
                lock.write_text(json.dumps(manifest))
                self.assertTrue(any(name in e for e in PINS["check"](self.root)))

    def test_toolchain(self):
        (self.root / "lean-toolchain").write_text("other")
        self.assertTrue(any("toolchain" in e for e in PINS["check"](self.root)))


if __name__ == "__main__":
    unittest.main()
