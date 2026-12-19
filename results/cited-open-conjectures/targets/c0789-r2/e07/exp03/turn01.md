```python
from itertools import combinations
from collections import Counter
import numpy as np

p, n = 37, 38                 # vertex 37 denotes infinity
inv = [0] + [pow(x, -1, p) for x in range(1, p)]

def action(M):
    a, b, c, d = M
    return tuple((a*x+b)*inv[y] % p if (y := (c*x+d) % p) else p
                 for x in range(p)) + ((a*inv[c] % p if c else p),)

t = action((0, 36, 1, 3))    # x -> -1/(x+3)
def cycle(f, x):
    out = [x]
    y = f(x)
    while y != x:
        out.append(y)
        y = f(y)
    return out

C = cycle(lambda x: t[x], 0)
assert len(C) == 19 and all(len(cycle(lambda x: t[x], v)) == 19 for v in range(n))

edges = list(combinations(range(n), 2))
lab = np.full((n, n), -1, dtype=int)
orbits, degrees = [], []
for e in edges:
    if lab[e] >= 0:
        continue
    O = cycle(lambda uv: tuple(sorted((t[uv[0]], t[uv[1]]))), e)
    assert len(O) == 19
    for u, v in O:
        lab[u, v] = lab[v, u] = len(orbits)
    orbits.append(O)
    degrees.append(np.bincount(np.array(O).ravel(), minlength=n))
assert len(orbits) == 37
seeds = [(i, j) for i, j in combinations(range(37), 2)
         if np.all(degrees[i] + degrees[j] == 2)]

# One determinant-one matrix per sign pair; use g(0)=min(g(C)) to
# take exactly one element of each right coset gT.
def matrices():
    for a in range(1, 19):
        for c in range(p):
            for b in range(p):
                yield (a, b, c, (1+b*c)*inv[a] % p)
    for c in range(1, 19):
        for d in range(p):
            yield (0, -inv[c] % p, c, d)

U, V = np.array(edges).T
base = 37*lab[U, V]
def transition(g):
    g = np.asarray(g)
    return np.bincount(base + lab[g[U], g[V]], minlength=37**2).reshape(37, 37)

reps, tables = [], []
ng = 0
for M in matrices():
    ng += 1
    g = action(M)
    if g[0] == min(g[x] for x in C):
        reps.append(M)
        tables.append(transition(g).astype(np.uint8))
assert ng == 25308 and len(reps) == 1332
D = np.stack(tables)

def overlaps(D, ij):
    i, j = ij
    return D[..., i, i] + D[..., i, j] + D[..., j, i] + D[..., j, j]

sizes, eligible, passed = Counter(), [], []
best = None
for ij in seeds:
    h = np.bincount(overlaps(D, ij), minlength=39)
    mult = int(h[38])         # number of cosets carrying the seed to itself
    assert mult and np.all(h % mult == 0)
    h //= mult               # histogram over DISTINCT developed factors
    size = int(h.sum())
    sizes[size] += 1
    if size != 666:
        continue
    eligible.append(ij)
    if best is None or h[2] > best[0]:
        best = (int(h[2]), ij, {k: int(v) for k, v in enumerate(h) if v})
    if h[2] == 665:
        passed.append(ij)

def describe(ij):
    return tuple(orbits[i][0] for i in ij)

print("PSL elements / cosets / edge orbits:", ng, len(reps), len(orbits))
print("orbit pairs / spanning 2-factors:", 666, len(seeds))
print("developed orbit size -> seed count:", dict(sorted(sizes.items())))
print("size-666 seeds passing every intersection:", [describe(x) for x in passed])
if best:
    print("best size-666 seed: count at overlap 2, seed edges, full histogram:",
          best[0], describe(best[1]), best[2])

# Seek a short reproducible exclusion certificate, first using translations.
left = set(eligible)
for b in range(1, 19):
    A = transition(action((1, b, 0, 1)))
    bad = {ij: int(overlaps(A, ij)) for ij in left if overlaps(A, ij) not in (2, 38)}
    if bad:
        left.difference_update(bad)
        print("translation", b, "rejected overlaps:", dict(sorted(Counter(bad.values()).items())),
              "remaining:", len(left))
    if not left:
        break
for r, M in enumerate(reps):
    if left == set(passed):
        break
    bad = {ij for ij in left if overlaps(D[r], ij) not in (2, 38)}
    if bad:
        left -= bad
        print("matrix", M, "rejects", len(bad), "remaining:", len(left))
assert left == set(passed)
```
