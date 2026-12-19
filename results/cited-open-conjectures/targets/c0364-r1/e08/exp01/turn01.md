```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, groupby
from pathlib import Path
import hashlib
import json
import tempfile
import numpy as np

contents = sorted(
    tuple(reversed(p)) for p in combinations_with_replacement(range(5), 7)
    if sum(p) == 16 and p[-1] == 4
)
hist = {mu: np.zeros(3**7, dtype=np.int64) for mu in contents}

@cache
def strips(p):
    moves = []
    for a, b in combinations_with_replacement(range(7), 2):
        q = list(p)
        q[a] += 1
        q[b] += 1
        # Interlacing with the old partition enforces a horizontal strip.
        if q[0] <= 4 and all(q[j] <= p[j-1] for j in range(1, 7)):
            moves.append((tuple(q), a, b))
    return moves

def visit(p, a, b, depth, code):
    if depth == 8:
        if p in hist:
            hist[p][code] += 1
        return
    for q, c, d in strips(p):
        threshold = 0 if a < c and b < d else (1 if a < d else 2)
        visit(q, c, d, depth + 1, 3*code + threshold)

visit((2,0,0,0,0,0,0), 0, 0, 1, 0)

def wall_cost(parts):
    return sum(k*(k-1)//2 for _, group in groupby(parts)
               for k in [sum(1 for _ in group)])

cases = []
totals = Counter()
by_content = []
screen = Counter()
digest = hashlib.sha256()
for mu in contents:
    counts = hist[mu].reshape((3,)*7)
    chains = int(counts.sum())
    for axis in range(7):
        counts = counts.cumsum(axis=axis)
    assert int(counts[(2,)*7]) == chains
    digest.update(bytes(mu))
    digest.update(counts.astype("<i8").tobytes())
    nthree = 0
    cm = wall_cost(mu + (0,))
    for gap, value in np.ndenumerate(counts):
        v = int(value)
        totals[min(v, 4)] += 1
        if v == 3:
            cases.append((mu, gap))
            nthree += 1
        lam = tuple(sum(gap[i:]) for i in range(8))
        cl = wall_cost(lam)
        if max(cl, cm) <= 9 and 2*cl + cm <= 13:
            screen[min(v, 4)] += 1
    by_content.append(("".join(map(str, mu)), chains, nthree))

work = Path(tempfile.mkdtemp(prefix="lr8_alltwo_"))
(work / "cases.json").write_text(json.dumps(cases), encoding="ascii")
print("contents, gap cells, coefficient-three cases:", len(contents), sum(totals.values()), len(cases))
print("base frequency (4 means >=4):", sorted(totals.items()))
print("under both wall-cost limits:", sorted(screen.items()))
print("content, unrestricted chains, coefficient-three gaps:", by_content)
print("base-table sha256:", digest.hexdigest())
print("case file:", work / "cases.json")
```
