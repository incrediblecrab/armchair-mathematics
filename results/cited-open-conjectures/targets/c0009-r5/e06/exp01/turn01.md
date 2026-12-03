```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
import random
import numpy as np
from pysat.solvers import Glucose4

start = monotonic()
n = 25
V = range(n)
edges = [(i, j) for i, j in combinations(V, 2) if min(j-i, n-j+i) <= 4]
assert len(edges) == 100
bit = [[0]*n for _ in V]
short = 0
for t, (i, j) in enumerate(edges):
    bit[i][j] = bit[j][i] = 1 << t
    if min(j-i, n-j+i) <= 2:
        short |= 1 << t

def literals(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()
        mask ^= b

negative = set()
for i, j, k, l in combinations(V, 4):
    for middle in (bit[j][l], bit[i][k]):
        if bit[i][l] and middle and bit[j][k]:
            negative.add(bit[i][l] | middle | bit[j][k])

positive = set()
for a,b,c,d,e,f,g,h,i in combinations(V, 9):
    positive.add(bit[a][b] | bit[b][c] | bit[c][d] | bit[d][e] |
                 bit[e][f] | bit[f][g] | bit[g][h] | bit[h][i] | bit[i][a])
hist = Counter(m.bit_count() for m in positive)
assert min(hist) == 5
print("variables, four-subsets, nine-subsets:", len(edges), comb(n,4), comb(n,9))
print("distinct path clauses:", len(negative), "distinct cycle clauses by length:",
      sorted(hist.items()), flush=True)

# Keep all positive clauses in a separation oracle; add only violated clauses to SAT.
masks = sorted(positive)
del positive
low64 = (1 << 64)-1
lo = np.fromiter((m & low64 for m in masks), dtype=np.uint64, count=len(masks))
hi = np.fromiter((m >> 64 for m in masks), dtype=np.uint64, count=len(masks))
initial = [m for m in masks if m.bit_count() == 5 or (m & short).bit_count() <= 2]
path_cnf = [[-v for v in literals(m)] for m in sorted(negative)]
active = list(initial)
s = Glucose4(bootstrap_with=path_cnf)
for m in active:
    s.add_clause(list(literals(m)))
print("initial positive clauses:", len(active), flush=True)
rng = random.Random(47925)
rounds = 0
while monotonic() - start < 240:
    rounds += 1
    s.conf_budget(30000)
    ans = s.solve_limited()
    if ans is False:
        print("UNSAT; rounds, active positive clauses, conflicts:",
              rounds, len(active), s.accum_stats()["conflicts"], flush=True)
        s.delete()
        # Verify the UNSAT result with a fresh solver on just the clauses used.
        from pysat.solvers import Minisat22
        with Minisat22(bootstrap_with=path_cnf) as check:
            for m in active:
                check.add_clause(list(literals(m)))
            check.conf_budget(500000)
            print("independent MiniSat result (False=UNSAT):", check.solve_limited(),
                  flush=True)
        break
    if ans is None:
        print("still solving; round, active, conflicts:", rounds, len(active),
              s.accum_stats()["conflicts"], flush=True)
        continue
    red = sum(1 << (v-1) for v in s.get_model() if 1 <= v <= 100)
    bad = np.flatnonzero(((lo & np.uint64(red & low64)) |
                          (hi & np.uint64(red >> 64))) == 0)
    if not len(bad):
        R = {edge for t, edge in enumerate(edges) if red >> t & 1}
        fwd = rev = cyc = 0
        for i,j,k,l in combinations(V,4):
            fwd += all(x in R for x in ((i,l),(j,l),(j,k)))
            rev += all(x in R for x in ((i,l),(i,k),(j,k)))
        for v in combinations(V,9):
            cyc += (v[0],v[-1]) not in R and all(x not in R for x in zip(v,v[1:]))
        print("RED =", sorted(R))
        print("independent counts (forward, reflected, blue cycle):", fwd, rev, cyc)
        assert (fwd,rev,cyc) == (0,0,0)
        break
    for ix in rng.sample(range(len(bad)), min(256, len(bad))):
        m = masks[int(bad[ix])]
        active.append(m)
        s.add_clause(list(literals(m)))
    if rounds % 50 == 0:
        print("round, active, violated:", rounds, len(active), len(bad), flush=True)
else:
    print("INCONCLUSIVE; rounds, active positive clauses, solver stats:",
          rounds, len(active), s.accum_stats())
```
