```python
from itertools import combinations, pairwise
from math import comb
from pysat.solvers import Solver
import time

def instance(n, k):
    V = range(n)
    ix = {e: i for i, e in enumerate(combinations(V, 2), 1)}
    neg = [[-ix[e] for e in combinations(S, 2)] for S in combinations(V, k)]
    pos = []
    for S in combinations(V, 6):
        path = [S[t] for t in (0, 5, 1, 4, 2, 3)]
        pos.append([ix[tuple(sorted(e))] for e in pairwise(path)])
    return ix, neg, pos

def check(n, red):
    r = sum(all(e in red for e in combinations(S, 2))
            for S in combinations(range(n), 5))
    b = sum(all(e not in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n), 6))
    return r, b

# The prompt contains no literal 24-vertex mask. Independently construct one
# by joining two ordered 12-vertex triangle-free-red avoiders in red.
ix, neg, pos = instance(12, 3)
with Solver(name='g4', bootstrap_with=neg + pos) as s:
    assert s.solve()
    model = set(s.get_model())
red12 = {e for e, v in ix.items() if v in model}
red24 = red12 | {(a+12,b+12) for a,b in red12}
red24.update((a,b) for a in range(12) for b in range(12,24))
mask = sum(1 << t for t,e in enumerate(combinations(range(24),2)) if e in red24)
print("24 red mask, lexicographic pairs starting at bit 0:", hex(mask))
print("24 red K5, blue AP6:", check(24, red24), flush=True)

ix, neg, pos = instance(25, 5)
print("25 variables and clause counts:", len(ix), len(neg), len(pos), flush=True)
assert (len(ix),len(neg),len(pos)) == (300,comb(25,5),comb(25,6))
with Solver(name='g4', bootstrap_with=neg + pos, with_proof=True) as s:
    s.conf_budget(5000)
    t = time.monotonic()
    result = s.solve_limited()
    print("unrestricted formula, bounded run:", result, s.accum_stats(),
          "seconds", round(time.monotonic()-t,2))
    if result is True:
        model = set(s.get_model())
        red = {e for e,v in ix.items() if v in model}
        print("25 mask and exact counts:",
              hex(sum(1 << (ix[e]-1) for e in red)), check(25,red))
    elif result is False:
        p = s.get_proof()
        print("proof length and final step:", len(p), p[-1:])
```

