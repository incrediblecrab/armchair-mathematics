```python
from pathlib import Path
import importlib.util
import json
import subprocess
import sys
import time
from collections import Counter

work = Path("nicol_trace_ysg4pcwn").resolve()
if not (work / "scan.py").is_file():
    print("Previous arithmetic kernel not retained; resume at index 179 with a self-contained kernel.")
else:
    spec = importlib.util.spec_from_file_location("nicol_scan", work / "scan.py")
    scan = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scan)
    log = work / "certs.jsonl"

    def records():
        return {r["i"]: r for line in log.read_text().splitlines()
                if line.strip() for r in [json.loads(line)]}

    rows = records()
    ix = 20
    while ix in rows and rows[ix]["status"] in ("ok", "constant"):
        ix += 1
    print("resuming at index", ix, "u =", scan.cases[ix], flush=True)
    subprocess.run([sys.executable, str(work / "scan.py"), str(ix)], check=True)

    rows = records()
    good = [r for r in rows.values() if r["status"] in ("ok", "constant")]
    print("saved statuses:", dict(Counter(r["status"] for r in rows.values())),
          "stripping events:", [(r["u"], r["removed"]) for r in good if r["removed"]],
          flush=True)
    if good:
        hardest = max((r for r in good if r.get("logs")), key=lambda r: len(r["logs"]))
        print("most modular partitions needed:", hardest["u"], hardest["logs"], flush=True)
        for omega in (4, 5):
            group = [r for r in good if len(scan.fac[r["u"]]) == omega and r.get("w")]
            if group:
                print("omega", omega, "bases", len(group), "lift exclusions",
                      sum(len(r["w"]) for r in group), "maximum first discrepancy index",
                      max(v[0] for r in group for v in r["w"].values()), flush=True)
```
