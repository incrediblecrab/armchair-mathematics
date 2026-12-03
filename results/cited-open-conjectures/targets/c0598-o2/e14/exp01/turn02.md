```python
from pathlib import Path
import sys, json
from collections import Counter
sys.path.insert(0, str(Path.cwd()))
from d11_patch import Patch, signatures, monotonic

ss = signatures()
assert len(ss) == 330 and sum(sum(s) < 11 for s in ss) == 210
records = []
start = monotonic()
for sig in ss:
    p = Patch(sig)
    try:
        p.root()
        ok, A = p.cleanmodel(min(start + 275, monotonic() + 1.2))
        records.append((sig, ok, A))
    finally:
        p.s.delete()
    if monotonic() >= start + 275:
        break
Path("d11_root.json").write_text(json.dumps(records))
print("one-round patch test:", len(records), "attempted of 330")
print("counts by (deg(r), status):",
      sorted(Counter((sum(s), str(ok)) for s, ok, _ in records).items()))
print("unresolved:", [s for s, ok, _ in records if ok is None] + ss[len(records):])
print("elapsed", round(monotonic() - start, 2))
```
