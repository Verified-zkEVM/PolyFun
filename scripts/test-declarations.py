#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Regression tests for declaration comparison and publishing without network access."""

import io
import json
import unittest
from unittest.mock import patch
import zipfile

from declarations import CHOICE, compare, render
import publish_declarations as publisher

BASE, HEAD, MERGE = ("a" * 40, "b" * 40, "c" * 40)
REPO = "Verified-zkEVM/PolyFun"
META = dict(number=770, base=BASE, head=HEAD, merge=MERGE)
ROW = dict(module="PolyFun.Control", line=9, kind="theorem", private=False, body=None,
           instance=None, simp=False, noncomputable=False, reducibility="semireducible",
           rfl=False, axioms=[], type="t", signature="f [Monad m] [LawfulMonad m] [Eval m] : P m")
RUN = dict(event="pull_request", conclusion="success", head_sha=HEAD, head_branch="topic",
           head_repository=dict(id=2), pull_requests=[], id=42, run_attempt=1)
PR = dict(number=770, state="open", head=dict(sha=HEAD, repo=dict(id=2), ref="topic"),
          base=dict(sha=BASE), merge_commit_sha=MERGE)


class ReportTests(unittest.TestCase):
    def test_statements_and_namespaces(self):
        new = dict(ROW, line=8, type="u", signature="f [Monad m] [Eval m] : P m")
        g = compare({"A.f": ROW, "B.f": ROW}, {"A.f": new, "C.f": ROW})
        self.assertEqual(g["Signatures"], [["A.f", "− [LawfulMonad m]",
                                            ["PolyFun.Control", 9], ["PolyFun.Control", 8]]])
        self.assertEqual(g["Removed"][0][0], "B.f")
        self.assertEqual(g["Added"][0][0], "C.f")
        self.assertFalse(any(compare({"f": ROW}, {"f": dict(ROW, line=100)}).values()))

    def test_metadata_and_private_helpers(self):
        a = dict(ROW, kind="def", body="old")
        b = dict(a, module="ToCslib.Test", simp=True, body="new", axioms=[CHOICE])
        g = compare({"f": a, "h": ROW}, {"f": b, "h": dict(ROW, rfl=True),
                                       "_private.Test.0.x": dict(ROW, private=True)})
        self.assertFalse(g["Added"] or g["Signatures"])
        for field in ("Moved", "Attributes", "Definition bodies", "Gained choice",
                      "Reflexivity", "Private helpers"):
            self.assertEqual(len(g[field]), 1)
        self.assertEqual(len(compare({"f": b}, {"f": a})["Lost choice"]), 1)

    def test_private_choice_changes_stay_out_of_public_counts(self):
        name = "_private.PolyFun.Loop.0.wpFold_iterateMBody"
        original = dict(ROW, private=True, axioms=[CHOICE, "propext"])
        revised = dict(original, line=12, axioms=["propext"])
        for a, b, change in [(original, revised, "Lost"), (revised, original, "Gained")]:
            groups = compare({name: a}, {name: b})
            self.assertEqual(groups["Private helpers"], [
                ["wpFold_iterateMBody", f"{change} {CHOICE}",
                 [a["module"], a["line"]], [b["module"], b["line"]]]])
            self.assertFalse(groups["Lost choice"] or groups["Gained choice"])
        self.assertFalse(any(compare({name: revised}, {name: dict(revised, line=15)}).values()))

    def test_summary(self):
        self.assertIn("unavailable", render(META, REPO, 42))
        bad = "x" + chr(96) + "\n@user [link](bad)"
        g = compare({}, {bad + str(i): ROW for i in range(100)})
        report = dict(META, groups=g)
        text = render(report, REPO, 42)
        self.assertNotIn("@user", text)
        self.assertIn("96 more", text)
        self.assertIn(f"/blob/{MERGE}/PolyFun/Control.lean#L9", text)
        self.assertNotIn("96 more", render(report, REPO, 42, full=True))

    def test_wrong_target(self):
        self.assertTrue(publisher.matches(RUN, PR, META))
        for change in (dict(state="closed"), dict(base=dict(sha=HEAD)), dict(merge_commit_sha=HEAD),
                       dict(head=dict(PR["head"], sha=BASE)), dict(head=dict(PR["head"], repo=dict(id=3)))):
            self.assertFalse(publisher.matches(RUN, dict(PR, **change), META))
        self.assertFalse(publisher.matches(dict(RUN, pull_requests=[dict(number=1)]), PR, META))

    @patch("publish_declarations.api")
    def test_publish_once_and_refresh(self, api):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as z:
            z.writestr("changes.json", json.dumps(META))
        for actor, old, expected in [
            ("contributor", 41, "POST"), ("github-actions[bot]", 41, "PATCH"),
            ("github-actions[bot]", 42, None), ("github-actions[bot]", 43, None),
        ]:
            comment = dict(id=10, user=dict(login=actor), body=f"{publisher.MARKER}{old} 1 -->")
            api.side_effect = [dict(artifacts=[dict(id=9, size_in_bytes=200)]),
                               data.getvalue(), PR, [comment], {}]
            publisher.publish(RUN, REPO)
            if expected:
                self.assertEqual(api.call_args.args[1], expected)
            else:
                self.assertEqual(api.call_count, 4)
            api.reset_mock()


if __name__ == "__main__":
    unittest.main()
