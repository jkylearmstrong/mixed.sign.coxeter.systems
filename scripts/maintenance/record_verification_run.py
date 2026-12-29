"""Add a run of ``lean-verify.yml`` to ``data/verification_runs.yml``.

The README and the Lean verification page quote the kernel verdicts from that file, so
nobody types them.  This script reads them from the run's logs with ``gh api``.

Usage::

    python scripts/maintenance/record_verification_run.py 52218272788     # one or more run ids

A step that has not finished, or a kernel that was killed, gets no verdict.  Run the script
again when the workflow has finished: the entry of the tag is replaced.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from base64 import b64decode
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
RUNS = ROOT / "data" / "verification_runs.yml"
REPO = "repos/jkylearmstrong/mixed.sign.coxeter.systems"

KERNELS = {
    "Lean default": "Lean",
    "Lean paranoid": "leanchecker-paranoid",
    "lean4lean": "lean4lean",
    "nanoda": "nanoda",
    "con-leche": "con-leche",
    "con-ron": "con-ron",
}


def parse_log(log: str) -> dict:
    """The kernels that accepted the proofs, and the number of declarations if a kernel says it."""
    accepted = [name for text, name in KERNELS.items()
                if re.search(rf"\b{re.escape(text)} kernel accepts the solution", log)]
    counts = re.findall(r"(?:accepted|checked) (\d+) declarations", log)
    return {"accepted": accepted, "declarations": max(map(int, counts), default=None)}


def _gh(path: str) -> str:
    return subprocess.run(["gh", "api", path], check=True, capture_output=True,
                          encoding="utf-8").stdout


def fetch(run_id: int) -> dict:
    run = json.loads(_gh(f"{REPO}/actions/runs/{run_id}"))
    names = json.loads(_gh(
        f"{REPO}/contents/lean/comparator_theorems.txt?ref={run['head_sha']}"))
    theorems = [n for n in b64decode(names["content"]).decode().splitlines() if n.strip()]
    entry = {"tag": run["head_branch"], "run": run_id, "commit": run["head_sha"],
             "date": run["created_at"][:10], "challenge_theorems": len(theorems)}
    for job in json.loads(_gh(f"{REPO}/actions/runs/{run_id}/jobs"))["jobs"]:
        step = next((s for s in ("comparator", "headline") if s in job["name"]), "closure")
        if job["status"] == "completed":
            entry[step] = parse_log(_gh(f"{REPO}/actions/jobs/{job['id']}/logs"))
    return entry


def main(run_ids: list[str]) -> None:
    text = RUNS.read_text(encoding="utf-8")
    header = text[: text.index("runs:")]
    by_tag = {r["tag"]: r for r in yaml.safe_load(text)["runs"] or []}
    for run_id in run_ids:
        entry = fetch(int(run_id))
        by_tag[entry["tag"]] = entry
    runs = sorted(by_tag.values(), key=lambda r: [int(x) for x in r["tag"][1:].split(".")])
    RUNS.write_text(header + yaml.safe_dump({"runs": runs}, sort_keys=False), encoding="utf-8")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(sys.argv[1:])
