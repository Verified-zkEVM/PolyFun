#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Publish a bounded summary from an untrusted CI artifact. Run only from the default branch."""

import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

from declarations import render

MARKER = "<!-- polyfun-declarations "
MAX_BYTES = 8 * 1024 * 1024


def api(path, method="GET", body=None, raw=False):
    cmd = ["gh", "api", "--method", method, path]
    if body is not None:
        cmd.extend(["--input", "-"])
    data = subprocess.check_output(cmd, input=json.dumps(body).encode() if body is not None else None)
    return data if raw else json.loads(data)


def read_artifact(data):
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        # Do not extract anything into the workflow checkout.
        info = archive.getinfo("changes.json")
        if info.file_size > MAX_BYTES:
            raise ValueError("Declaration report exceeds size limit")
        return json.loads(archive.read(info))


def matches(run, pr, report):
    """The artifact supplies a hint, never authority to post on an arbitrary PR."""
    linked = run.get("pull_requests") or []
    return (
        pr["state"] == "open"
        and pr["number"] == report["number"]
        and (not linked or any(p["number"] == pr["number"] for p in linked))
        and pr["head"]["repo"] and run["head_repository"]
        and pr["head"]["repo"]["id"] == run["head_repository"]["id"]
        and pr["head"]["ref"] == run["head_branch"]
        and pr["head"]["sha"] == run["head_sha"] == report["head"]
        and pr["merge_commit_sha"] is not None
        and pr["merge_commit_sha"] == report["merge"]
    )


def publish(run, repo):
    if run["event"] != "pull_request" or run["conclusion"] != "success":
        return
    root = f"repos/{repo}"
    run_id, attempt = run["id"], run["run_attempt"]
    name = f"declarations-{attempt}"
    artifacts = api(f"{root}/actions/runs/{run_id}/artifacts?name={name}")["artifacts"]
    if len(artifacts) != 1 or artifacts[0]["size_in_bytes"] > MAX_BYTES:
        return
    data = api(f"{root}/actions/artifacts/{artifacts[0]['id']}/zip", raw=True)
    report = read_artifact(data)
    number = report["number"]
    if type(number) is not int or number <= 0:
        raise ValueError("Invalid PR number")
    pr = api(f"{root}/pulls/{number}")
    if not matches(run, pr, report):
        return
    # The PR's base SHA can lag behind its test merge. Check the actual parents
    # using the merge revision from GitHub, independent of the artifact.
    merge = api(f"{root}/git/commits/{pr['merge_commit_sha']}")
    if [p["sha"] for p in merge["parents"]] != [report["base"], report["head"]]:
        return

    # Only this trusted renderer supplies Markdown structure and link destinations.
    marker = f"{MARKER}{run_id} {attempt} -->"
    body = marker + "\n\n" + render(report, repo, run_id)
    comments = f"{root}/issues/{number}/comments"
    page = 1
    while True:
        batch = api(f"{comments}?per_page=100&page={page}")
        for comment in batch:
            if comment["user"]["login"] != "github-actions[bot]":
                continue
            match = re.match(MARKER + r"(\d+) (\d+) -->", comment["body"])
            if match:
                if tuple(map(int, match.groups())) < (run_id, attempt):
                    api(f"{root}/issues/comments/{comment['id']}", "PATCH", {"body": body})
                return
        if len(batch) < 100:
            break
        page += 1
    api(comments, "POST", {"body": body})


if __name__ == "__main__":
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    publish(event["workflow_run"], os.environ["GITHUB_REPOSITORY"])
