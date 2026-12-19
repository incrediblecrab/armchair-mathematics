```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 31
G = (1 << n) - 1

def rot(x, t):
    return ((x << t) & G) | (x >> (n - t))

def subsets(x):
    out = [0]
    while x:
        bit = x & -x
        out += [s | bit for s in out]
        x ^= bit
    return out

def points(x):
    return [i for i in range(n) if x >> i & 1]

stats = Counter()
by_d = Counter()
sample = {}

def test(B, t, batch):
    A1 = rot(B, t)
    K, U = B & A1, B | A1
    P, Q = B ^ K, A1 ^ K
    d = P.bit_count()
    if not 1 <= d <= 8:
        return
    stats[batch, "eligible"] += 1
    inside = [rot(B, s) for s in range(n) if rot(B, s) & ~U == 0]
    if len(inside) < 3:
        return
    stats[batch, "third in union"] += 1
    L, R = subsets(Q)[:-1], subsets(P)[:-1]

    def sig(S):
        return sum(1 << i for i, C in enumerate(inside) if C & ~S == 0)

    l = np.array([sig(B | v) for v in L], dtype=np.uint32)
    r = np.array([sig(A1 | w) for w in R], dtype=np.uint32)
    graph = (l[:, None] & r[None, :]) == 0
    matching = maximum_bipartite_matching(csr_matrix(graph), perm_type="column")
    used = matching >= 0
    assert len(set(matching[used])) == int(used.sum())
    assert graph[np.flatnonzero(used), matching[used]].all()
    deficit = len(L) - int(used.sum())
    by_d[batch, d, deficit] += 1

    if deficit:
        X = set(np.flatnonzero(~used).tolist())
        while True:
            N = set(np.flatnonzero(graph[sorted(X)].any(axis=0)).tolist())
            Y = X | {i for i, j in enumerate(matching) if j in N}
            if X == Y:
                break
            X = Y
        assert len(X) - len(N) == deficit
        traces = [U] + [B | L[i] for i in sorted(X)] + [
            A1 | R[j] for j in range(len(R)) if j not in N]
        assert len(set(traces)) == (1 << d) + deficit
        for i, S in enumerate(traces):
            assert all(any(C & ~(S & T) == 0 for C in inside) for T in traces[:i+1])
        print("COUNTEREXAMPLE B,t =", points(B), t, "traces as integer masks =", traces)
        print("outside bits free; size,star =", len(traces) << (n-U.bit_count()),
              1 << (n-B.bit_count()), flush=True)
        raise SystemExit

    # Independently construct a perfect matching using only the empty-empty
    # edge and layers |V|+|W|=d. On those layers a forbidden pair must
    # equal a translate, not merely contain one.
    blocked = [C for C in inside if C & K == K and C not in (B, A1)]
    assert len(blocked) <= d - 1
    assert graph[0, 0]
    for k in range(1, d):
        I = [i for i, v in enumerate(L) if v.bit_count() == k]
        J = [j for j, w in enumerate(R) if w.bit_count() == d-k]
        m = len(I)
        assert m == len(J)
        pos = {R[j]: h for h, j in enumerate(J)}
        src = {L[i]: h for h, i in enumerate(I)}
        bad = {(pos[C & P] - src[C & Q]) % m
               for C in blocked if (C & Q).bit_count() == k}
        shift = next(h for h in range(m) if h not in bad)
        assert graph[I, [J[(h + shift) % m] for h in range(m)]].all()

    key = batch, d
    if key not in sample or len(blocked) > sample[key][0]:
        sample[key] = (len(blocked), points(B), t, len(inside), int(graph.sum()),
                       int(used.sum()), 1 << (n-B.bit_count()))

# Every translation orbit of a mask with <=5 points or <=5 holes.
# Since 31 is prime, scaling by t^{-1} normalizes any marked shift to 1.
for k in range(1, 6):
    reps = 0
    for rest in combinations(range(1, n), k-1):
        B = 1 + sum(1 << i for i in rest)
        if any(rot(B, n-i) < B for i in rest):
            continue
        reps += 1
        test(B, 1, "small")
        test(G ^ B, 1, "small")
    assert n * reps == comb(n, k)

# Include pairs with large trace graphs and many translates in the union.
for t in range(1, 16):
    test((1 << 13)-1, t, "interval")
    for a in range(4, 9):
        for gap in range(4, 9):
            for b in range(4, 9):
                B = ((1 << a)-1) | (((1 << b)-1) << (a+gap))
                test(B, t, "two runs")

for batch in ("small", "interval", "two runs"):
    print(batch, "eligible / third in union:", stats[batch, "eligible"],
          stats[batch, "third in union"], "perfect matchings by d:",
          [by_d[batch, d, 0] for d in range(1, 9)])
for key in (("interval", 8), ("two runs", 8)):
    print(key, "(balanced forbidden pairs,B,t,inside,conflict edges,matching,star):",
          sample.get(key))

# With t=1, d is the number of cyclic runs, hence there are 2*C(31,2d)
# labelled masks. The minimum size of a nontrivial balanced layer is d.
print("d, marked classes modulo translation after normalizing t, smallest layer:")
for d in range(1, 16):
    print(d, 2*comb(31, 2*d)//31,
          min((comb(d, j) for j in range(1, d)), default=None))
```
