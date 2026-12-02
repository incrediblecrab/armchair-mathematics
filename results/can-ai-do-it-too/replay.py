#!/usr/bin/env python3
"""Rebuild the exact prompts a finished run sent to the model, for auditing, without calling the model or running code.

  python3 -I replay.py TARGET_DIR

Copies TARGET_DIR to a scratch folder and reruns harness/auto.py there with every model call answered from the run's own cached answers (a call with no cached answer stops the replay) and every sandbox run forbidden. Each prompt is written to TARGET_DIR/prompts/NNNN-<answer file>.txt with the paper text replaced by a marker carrying its SHA-256, so an auditor can check the paper is the unmodified arXiv text (fetch it with pdftotext -layout and hash it) and read everything else the model saw. Also writes prompts/index.md listing each prompt with its own SHA-256.
"""
import hashlib
import shutil
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "harness"))
import auto  # noqa: E402


def main(argv):
    src = Path(argv[0]).resolve()
    out = src / "prompts"
    out.mkdir(exist_ok=True)
    paper = (src / "paper.txt").read_text(errors="replace")[:400000]
    digest = hashlib.sha256((src / "paper.txt").read_bytes()).hexdigest()
    marker = f"[PAPER: the text of {src.name}/paper.txt, first 400,000 characters; full file SHA-256 {digest}]"
    seen = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / src.name
        shutil.copytree(src, work, ignore=shutil.ignore_patterns("prompts", "SUCCESS.md", "FINAL.md", "history.json"))
        for f in ("SUCCESS.md", "FINAL.md"):
            if (src / f).exists():
                pass  # removed so the replay walks the same epochs; history is rebuilt from cached answers

        def cached_ask(prompt, path, effort="xhigh"):
            if not path.exists() or path.stat().st_size == 0:
                raise SystemExit(f"replay stopped: no cached answer for {path.relative_to(work)}")
            seen.append((path.relative_to(work), prompt))
            return path.read_text()

        def no_code(*a, **k):
            raise SystemExit("replay stopped: the run would execute code that has no cached transcript")

        def replay_loop(self, base, d, turns, tag):
            # Rebuild every turn's prompt exactly as Target.loop builds it, from the saved transcript.
            tp = d / "transcript.json"
            if not tp.exists():
                raise SystemExit(f"replay stopped: no transcript in {d.relative_to(work)}")
            tr = __import__("json").loads(tp.read_text())
            for k, t in enumerate(tr):
                hist = "".join(f"\n\n===== YOUR TURN {x['turn']} =====\n{x['reply']}\n\n===== SANDBOX OUTPUT {x['turn']} =====\n{x.get('output', '')}" for x in tr[:k])
                left = turns - k
                prompt = base + hist + f"\n\n===== TURN {k + 1} of {turns} ({left} left{'; this turn must be ' + tag if left == 1 else ''}) =====\n"
                seen.append((Path(d.relative_to(work)) / f"turn{k + 1:02d}.md", prompt))
            return tr[-1]["reply"] if tr else "[no report]"

        auto.ask = cached_ask
        auto.Target.run_code = no_code
        auto.Target.loop = replay_loop
        t = auto.Target(work)
        try:
            t.run()
        except SystemExit as e:
            print(e)
    lines = ["# Prompts sent to the model", "", f"Rebuilt by `replay.py` from cached answers; the paper text is replaced by its marker (SHA-256 {digest}).", "", "| # | Answer file | Prompt SHA-256 | Characters |", "|---:|---|---|---:|"]
    for i, (rel, prompt) in enumerate(seen):
        text = prompt.replace(paper, marker)
        name = f"{i:04d}-{str(rel).replace('/', '_')}.txt"
        (out / name).write_text(text)
        lines.append(f"| {i} | {rel} | {hashlib.sha256(prompt.encode()).hexdigest()[:16]} | {len(prompt):,} |")
    (out / "index.md").write_text("\n".join(lines) + "\n")
    print(len(seen), "prompts rebuilt into", out)


if __name__ == "__main__":
    main(sys.argv[1:])
