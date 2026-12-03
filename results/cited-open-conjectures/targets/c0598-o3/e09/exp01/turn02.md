```python
from pathlib import Path
from collections import Counter
import sys

work = Path("/tmp/p6hole2_6wce9ih2")
sys.path.insert(0, str(work))
from engine import *

def classify(G, common):
    T = outside(G, common)
    dom = cds(G, T)
    if dom is not None and not dom[1]:
        return "CDS5", dom[0], len(T), ()
    for pairs in (False, True):
        win, hist = game(G, T, pairs)
        if win is not None:
            return ("game-pairs" if pairs else "game-full"), win, len(T), tuple(hist)
    return "branch", dom, len(T), tuple(hist)

roots = Counter()
children = Counter()
residual = []
for k, G, common in cores():
    mode, arg, size, hist = classify(G, common)
    roots[mode] += 1
    if mode != "branch":
        continue
    assert arg is not None
    S, missed = arg
    counts = Counter()
    for m in missed:
        H = append(G, m)
        cm, ca, sz, hh = classify(H, common)
        counts[cm] += 1
        children[cm] += 1
        if cm == "branch":
            residual.append((k, m, sz, None if ca is None else (ca[0], ca[1]), hh))
    print("root", k, "types", size, "five-set", S, "witness masks", missed,
          "child verdicts", dict(counts), flush=True)
print("root totals", dict(roots), "child totals", dict(children))
print("unresolved children", len(residual))
for row in residual[:20]:
    print(row)
```
