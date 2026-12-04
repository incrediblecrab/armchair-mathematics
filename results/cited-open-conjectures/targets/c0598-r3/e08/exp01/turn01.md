```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache

# Order 23, low-degree slice. A connected P6-free graph has a dominating
# biclique (not necessarily induced) or a dominating induced C6
# (van 't Hof--Paulusma). First bound the size of each such case.
n = 23
for d in range(3, 6):
    bicliques = [(a, b) for a in range(1, d + 1) for b in range(a, d + 1)
                 if (d + 1) * (a + b) - 2*a*b >= n]
    # A vertex seeing exactly one cycle vertex extends a P5 of the C6.
    print("degree cap", d, "possible biclique sizes", bicliques,
          "dominating C6 order bound", 6 + 6*(d-2)//2)

# The remaining K_{1,5} case has root v, its five neighbors X, and a
# 17-vertex residual R. Encode each r by its NONEMPTY neighborhood in X.
# Enumerate all such incidence matrices modulo permutations of R and X.
# Sum of unused X degree slots + duplicate incidences + 2|E(X)| = 3.
D = 5
multi = [s for s in range(1, 32) if s.bit_count() >= 2]
perms = list(permutations(range(5)))
maps = {p: tuple(sum(1 << p[i] for i in range(5) if s >> i & 1)
                 for s in range(32)) for p in perms}

def extras(left, lo=0):
    yield ()
    for j in range(lo, len(multi)):
        s = multi[j]
        cost = s.bit_count() - 1
        if cost <= left:
            for t in extras(left - cost, j):
                yield (s,) + t

def profiles(e):
    seen = set()
    group = [maps[p] for p in perms if not e or {p[0], p[1]} == {0, 1}]
    for ex in extras(3-2*e):
        waste = 3-2*e-sum(s.bit_count()-1 for s in ex)
        for unused in combinations_with_replacement(range(5), waste):
            singles = [4 - int(e and i < 2) - unused.count(i)
                       - sum(s >> i & 1 for s in ex) for i in range(5)]
            if min(singles) < 0:
                continue
            key = tuple(sorted(ex + tuple(1 << i for i in range(5)
                                          for _ in range(singles[i]))))
            assert len(key) == 17
            if key in seen:
                continue
            seen.update(tuple(sorted(m[s] for s in key)) for m in group)
            yield key

def has_p6(A):
    def extend(u, forbidden, size):
        if size == 6:
            return True
        avail = A[u] & ~forbidden
        f = forbidden | A[u] | (1 << u)
        while avail:
            b = avail & -avail
            avail -= b
            if extend(b.bit_length()-1, f, size+1):
                return True
        return False
    return any(extend(i, 1 << i, 1) for i in range(len(A)))

@lru_cache(None)
def path_allowed(e, cols):
    # Exact induced graph on v, X, and an induced path in R, all edges known.
    A = [0]*(6+len(cols))
    def edge(u, v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    for i in range(5):
        edge(5, i)
    if e:
        edge(0, 1)
    for j, s in enumerate(cols, 6):
        for i in range(5):
            if s >> i & 1:
                edge(i, j)
        if j > 6:
            edge(j-1, j)
    return not has_p6(A)

def longest_feasible(e, key):
    counts = Counter(key)
    def visit(prefix):
        best = len(prefix)
        if best == 5:
            return best
        for s in counts:
            if counts[s] and path_allowed(e, prefix+(s,)):
                counts[s] -= 1
                best = max(best, visit(prefix+(s,)))
                counts[s] += 1
                if best == 5:
                    break
        return best
    return visit(())

for e in (0, 1):
    hist = Counter()
    survivors = []
    for key in profiles(e):
        L = longest_feasible(e, key)
        hist[L] += 1
        if L == 5:
            survivors.append(key)
    print("Delta=5 |R|=17 |E(X)|=", e, "incidence orbits", sum(hist.values()),
          "max feasible residual path order (capped at 5)", sorted(hist.items()))
    if survivors:
        print("first P5-admitting profile:", survivors[0])
```
