#!/usr/bin/env python3
"""Run every discovery script that has no verdict yet on the public repository incrediblecrab/armchair-mathematics (search.yml: network off, 25 minutes).

  python3 -I discovery/dispatch.py [--inflight N]

Covers discovery/kill/<n>/script.py, .../verify/script.py and .../round2/script.py, skipping any folder with a HOLD file. Each script is sent gzip+base64 as a workflow_dispatch input (the runner checks out nothing); its output comes back as a one-day artifact and is written to stdout.txt and verdict.json beside the script, as discovery.yml did in the private repository. Resumable: folders that already have verdict.json are skipped.
"""
import base64
import gzip
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RUNNER = "incrediblecrab/armchair-mathematics"  # its search.yml


def gh(*args):
    return subprocess.run(["gh", *args], capture_output=True, text=True)


def verdict(d, out):
    code = "?"
    for line in reversed(out.splitlines()):
        if line.startswith("[exit "):
            code = line[6:].rstrip("]")
            break
    (d / "stdout.txt").write_text(out)
    lines = [l for l in out.splitlines() if l.strip().startswith("{")]
    try:
        v = json.loads(lines[-1])
    except Exception:
        v = {"status": "error", "note": "no JSON verdict" + (" (timed out)" if code == "124" else "")}
    v["exit"] = code
    (d / "verdict.json").write_text(json.dumps(v, indent=1) + "\n")


def main(argv):
    inflight = int(argv[argv.index("--inflight") + 1]) if "--inflight" in argv else 8
    todo = sorted(p.parent for p in (ROOT / "kill").rglob("script.py") if not (p.parent / "verdict.json").exists() and not (p.parent / "HOLD").exists())
    print(len(todo), "scripts to run", flush=True)
    pending = {}  # tag -> folder
    done = 0
    while todo or pending:
        while todo and len(pending) < inflight:
            d = todo.pop(0)
            tag = "d-" + "-".join(d.relative_to(ROOT / "kill").parts) + "-" + str(int(time.time()))
            payload = base64.b64encode(gzip.compress((d / "script.py").read_bytes())).decode()
            if len(payload) > 60000:
                (d / "verdict.json").write_text(json.dumps({"status": "error", "note": "script too large to dispatch"}) + "\n")
                continue
            r = gh("workflow", "run", "search.yml", "-R", RUNNER, "-f", f"tag={tag}", "-f", f"code={payload}")
            if r.returncode != 0:
                todo.append(d)
                time.sleep(30)
                continue
            pending[tag] = d
            time.sleep(2)
        time.sleep(30)
        q = gh("run", "list", "-R", RUNNER, "--workflow", "search.yml", "--limit", "200", "--json", "databaseId,displayTitle,status")
        try:
            runs = {x["displayTitle"].removeprefix("search "): x for x in json.loads(q.stdout)}
        except Exception:
            continue
        for tag in list(pending):
            x = runs.get(tag)
            if not x or x["status"] != "completed":
                continue
            with tempfile.TemporaryDirectory() as tmp:
                gh("run", "download", str(x["databaseId"]), "-R", RUNNER, "-n", tag, "-D", tmp)
                f = Path(tmp) / "out.txt"
                out = f.read_text(errors="replace") if f.exists() else "[no output artifact; the job failed before the script ran]\n[exit ?]"
            verdict(pending.pop(tag), out)
            done += 1
        print(f"done {done}, in flight {len(pending)}, queued {len(todo)}", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
