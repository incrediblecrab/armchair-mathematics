```python
from collections import Counter
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 25
D = set(range(11)) - {5}
outside = sorted(set(range(n)) - D)

def mask(points):
    return sum(1 << i for i in points)

def subsets(h):
    x = h
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & h

hosts = [mask((i + t) % n for i in D) for t in range(n)]
A = set(subsets(hosts[0]))
votes = Counter(x for t in (-2, -1, 0, 1, 2) for x in subsets(hosts[t]))
M = {x for x, v in votes.items() if v >= 3}
allowed = np.zeros(1 << n, dtype=bool)
for h in hosts:
    allowed[list(subsets(h))] = True

print("|A|, |M|, distinct hosted words:", len(A), len(M), int(allowed.sum()), flush=True)
best = len(A)
winner = None
for k in range(4):
    optima, overlaps, matches = Counter(), Counter(), Counter()
    for points in combinations(outside, k):
        z = mask(points)
        C = {z ^ x for x in M}
        L = np.array(sorted(C - A), dtype=np.int32)
        R = np.array(sorted(A - C), dtype=np.int32)
        bad = ~allowed[L[:, None] ^ R[None, :]]
        mate = maximum_bipartite_matching(csr_matrix(bad), perm_type="column")
        paired = np.flatnonzero(mate >= 0)
        m = len(paired)
        assert len(set(mate[paired])) == m and bad[paired, mate[paired]].all()
        opt = len(A) + len(L) - m
        optima[opt] += 1
        overlaps[len(A & C)] += 1
        matches[m] += 1

        if m < len(L):
            # Alternating reachability gives a cover certifying maximality.
            inverse = np.full(len(R), -1, dtype=int)
            inverse[mate[paired]] = paired
            U = mate < 0
            V = np.zeros(len(R), dtype=bool)
            while True:
                new = bad[U].any(axis=0) & ~V
                if not new.any():
                    break
                assert (inverse[new] >= 0).all()
                V |= new
                U[inverse[new]] = True
            assert int((~U).sum() + V.sum()) == m and not bad[U][:, ~V].any()
            if opt > best:
                best = opt
                winner = (points, (A & C) | set(map(int, L[U])) | set(map(int, R[~V])))
    print("weight", k, "shifts", sum(optima.values()),
          "optimum:frequency", sorted(optima.items()),
          "overlap:frequency", sorted(overlaps.items()),
          "matching:frequency", sorted(matches.items()), flush=True)

if winner is None:
    print("No gain. Every matching saturates C minus A; A attains every upper bound.")
else:
    points, F = winner
    assert len(F) == best
    for i in range(n):
        b = 1 << i
        F = {x ^ b if x & b and (x ^ b) not in F else x for x in F}
    assert len(F) == best
    assert all((x ^ (1 << i)) in F for x in F for i in range(n) if x >> i & 1)
    maxima = sorted(x for x in F if not any((x | (1 << i)) in F for i in range(n) if not (x >> i & 1)))
    assert set().union(*(set(subsets(x)) for x in maxima)) == F
    witnesses = Counter()
    for j, x in enumerate(maxima):
        for y in maxima[j:]:
            t = next(t for t, h in enumerate(hosts) if ((x | y) & ~h) == 0)
            witnesses[t] += 1
    print("WIN: z =", points, "size =", best, "density =", f"{best}/2^25")
    print("Maximal omission masks (bit i = residue i):", maxima)
    print("Least witnessing shift for every unordered pair including self: histogram", sorted(witnesses.items()))
```
