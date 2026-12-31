#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Compare two compiled inventories and render the advisory PolyFun PR report."""

from __future__ import annotations

import difflib
import json
from pathlib import Path
import re
import sys
from urllib.parse import quote

CHOICE = "Classical.choice"
ATTRS = ("kind", "instance", "simp", "reducibility", "noncomputable")
GROUPS = (
    "Signatures", "Added", "Removed", "Attributes", "Moved", "Gained choice",
    "Lost choice", "Reflexivity", "Definition bodies", "Other axioms", "Private helpers",
)


def signature_change(old, new):
    """Keep a whole instance argument together when two adjacent arguments end alike."""
    def tokens(s):
        return re.findall(r"\[[^\[\]]*\]|\S+", s)

    a, b = tokens(old), tokens(new)
    parts = []
    for op, i, j, k, l in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op != "equal":
            if i != j:
                parts.append("− " + " ".join(a[i:j]))
            if k != l:
                parts.append("+ " + " ".join(b[k:l]))
    return "  ".join(parts) or "Elaborated type changed"


def compare(before, after):
    groups = {g: [] for g in GROUPS}

    def loc(row):
        return [row["module"], row["line"]] if row else None

    for key in sorted(before.keys() | after.keys()):
        a, b = before.get(key), after.get(key)
        name = re.sub(r"^_private\..*?\.\d+\.", "", key)

        def add(group, detail):
            groups[group].append([name, detail, loc(a), loc(b)])

        if (a or b)["private"]:
            if not a or not b:
                add("Private helpers", "Added" if b else "Removed")
            elif (CHOICE in a["axioms"]) != (CHOICE in b["axioms"]):
                change = "Gained" if CHOICE in b["axioms"] else "Lost"
                add("Private helpers", f"{change} {CHOICE}")
            continue
        if not a or not b:
            row = a or b
            detail = row["kind"] + (" · uses choice" if CHOICE in row["axioms"] else "")
            add("Added" if b else "Removed", detail)
            continue
        if a["type"] != b["type"] or a["signature"] != b["signature"]:
            add("Signatures", signature_change(a["signature"], b["signature"]))
        attrs = [f"{k} {a[k]} → {b[k]}" for k in ATTRS if a[k] != b[k]]
        if attrs:
            add("Attributes", ", ".join(attrs))
        if a["module"] != b["module"]:
            add("Moved", a["module"] + " → " + b["module"])
        if a["rfl"] != b["rfl"]:
            add("Reflexivity", "Now rfl" if b["rfl"] else "No longer rfl")
        if a["body"] != b["body"]:
            add("Definition bodies", "Term fingerprint changed")
        old, new = set(a["axioms"]), set(b["axioms"])
        if CHOICE in old ^ new:
            add("Gained choice" if CHOICE in new else "Lost choice", b["kind"])
        changes = ["+ " + ax for ax in sorted(new - old - {CHOICE})]
        changes += ["− " + ax for ax in sorted(old - new - {CHOICE})]
        if changes:
            add("Other axioms", ", ".join(changes))
    return groups


def code(value, limit):
    # Artifact strings are untrusted. Keep them inside a single inline code span.
    s = " ".join(value.split()).replace(chr(96), "′").replace("@", "＠")
    if len(s) > limit:
        s = s[:limit] + "…"
    return chr(96) + " " + (s or "—") + " " + chr(96)


def render(report, repo, run_id, *, full=False):
    base, merge = report["base"], report["merge"]
    if not all(re.fullmatch("[0-9a-f]{40}", s) for s in (base, merge)):
        raise ValueError("Expected full Git revisions")
    url = f"https://github.com/{repo}"
    run = f"{url}/actions/runs/{run_id}"
    lines = ["## PolyFun declarations", "",
             f"PolyFun and ToCslib · base {code(base[:9], 9)} → test merge {code(merge[:9], 9)}",
             ""]
    if "groups" not in report:
        return "\n".join(lines + [f"Comparison unavailable. [Check the build log]({run})."])
    groups = report["groups"]
    lines += [" · ".join(f"{g} **{len(groups[g])}**" for g in GROUPS[:5]),
              f"\n**Classical.choice** · {len(groups['Gained choice'])} gained, "
              f"{len(groups['Lost choice'])} lost among existing public declarations.", ""]

    def source(label, sha, loc):
        mod, line = loc
        if not re.fullmatch(r"[\w']+(\.[\w']+)*", mod) or type(line) is not int or line < 1:
            return ""
        path = quote(mod.replace(".", "/"))
        return f"[{label}]({url}/blob/{sha}/{path}.lean#L{line})"

    for group in GROUPS:
        rows = groups[group]
        if not rows:
            continue
        header = f"{group} ({len(rows)})"
        fold = not full and group in GROUPS[6:]
        lines.extend([f"<details><summary>{header}</summary>" if fold else f"### {header}", ""])
        if group == "Definition bodies":
            lines += ["A proof field can change a definition’s fingerprint without changing its behavior.", ""]
        limit = len(rows) if full else 4
        for name, detail, old, new in rows[:limit]:
            links = [source(label, sha, loc) for label, sha, loc in
                     (("before", base, old), ("after", merge, new)) if loc]
            lines.append(f"- {code(name, 500 if full else 120)} · "
                         f"{code(detail, 2000 if full else 240)} · " + " · ".join(links))
        if limit < len(rows):
            lines.append(f"- {len(rows) - limit} more in the full report.")
        lines.append("")
        if fold:
            lines.extend(["</details>", ""])
    lines += ["Counts can overlap. Only declarations with source locations are compared. "
              "Changes confined to proof text are omitted.",
              f"\n[Full report in the run artifacts]({run})"]
    body = "\n".join(lines)
    if not full and len(body.encode()) > 60000:
        return "\n".join(lines[:7] + [f"[Full report]({run})"])
    return body


if __name__ == "__main__":
    before_file, after_file, output, repo, run, number, base, head, merge = sys.argv[1:]
    report = dict(number=int(number), base=base, head=head, merge=merge)
    directory = Path(output)
    directory.mkdir(exist_ok=True)
    if before_file != "-":
        before, after = (json.loads(Path(f).read_text()) for f in (before_file, after_file))
        if not before or not after:
            raise ValueError("Empty declaration inventory")
        report["groups"] = compare(before, after)
    (directory / "report.md").write_text(render(report, repo, run, full=True))
    (directory / "changes.json").write_text(json.dumps(report, ensure_ascii=False))
    print(render(report, repo, run))
