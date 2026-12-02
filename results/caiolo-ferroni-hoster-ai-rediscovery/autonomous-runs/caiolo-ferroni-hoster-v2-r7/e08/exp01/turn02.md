```python
from pathlib import Path
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from time import monotonic
import sys

work = Path("tensor_chow_2j5qwxsr").resolve()
sys.path.insert(0, str(work))
import engine as e

start = monotonic()
cases = e.reps(6)
print("rank 11:", len(cases), "orbits covering", sum(n for _, n in cases),
      "signed direction multisets", flush=True)

dest = work / "rank11.txt"
rows = literal_eval(dest.read_text()) if dest.exists() else []
assert [row[:2] for row in rows] == cases[:len(rows)]
for i in range(len(rows), len(cases)):
    labels, mult = cases[i]
    g, st = e.test(labels)
    rows.append((labels, mult, g, st))
    deficit = st[1] - st[2] != st[0]
    if i < 2 or i % 25 == 0 or deficit:
        print("case", i, labels, "orbit", mult, "gamma", g, "Sturm", st,
              "seconds", round(monotonic()-start, 1), flush=True)
    if i % 25 == 0 or deficit:
        dest.write_text(repr(rows))
    if deficit or monotonic() - start > 240:
        break
dest.write_text(repr(rows))

def scaled(g, a, b):
    return sum(c * (-a)**i * b**(len(g)-1-i) for i, c in enumerate(g))

for rank, data in [(9, literal_eval((work/"rank9.txt").read_text())), (11, rows)]:
    gs = sorted({row[2] for row in data})
    d = (rank-1)//2
    print("rank", rank, "orbits tested", len(data), "covered", sum(row[1] for row in data),
          "distinct gamma", len(gs), "Sturm histogram", dict(Counter(row[3] for row in data)))
    ratio, labels, j = min((Fraction(g[j]**2, g[j-1]*g[j+1]), labels, j)
                           for labels, _, g, _ in data for j in range(1, d)
                           if g[j-1]*g[j+1])
    print("minimum adjacent ratio", ratio, "at", labels, "index", j)
    # Pick a common rational strictly between successive roots; sign changes
    # from zero through these cuts to minus infinity certify the entire set.
    xs = sorted({Fraction(a,b) for a in range(1,17) for b in range(1,257)})
    cuts = []
    lo = Fraction(0)
    for j in range(1,d):
        for x in xs:
            if x <= lo:
                continue
            margin = min((-1)**j * scaled(g, x.numerator, x.denominator) for g in gs)
            if margin > 0:
                cuts.append((-x, margin))
                lo = x
                break
        else:
            break
    print("common cuts (t, minimum signed denominator-cleared value):", cuts,
          "complete sign certificate:", len(cuts)==d-1 and all(g[0]>0 and g[-1]>0 for g in gs),
          flush=True)
```
