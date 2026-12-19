```python
from itertools import combinations, permutations
from math import comb
import numpy as np

# Types 0..6 are x,a,b,y,c,d,e; types 7..12 are z0..z5.
names = ["x", "a", "b", "y", "c", "d", "e"] + [f"z{i}" for i in range(6)]
w = [3**i for i in range(13)]
N = 3**13
codes = np.arange(N, dtype=np.int32)
D = np.array([(codes // h % 3).astype(np.uint8) for h in w])
size = D.sum(axis=0, dtype=np.uint8)
S = codes[size == 12]
C = N - 1 - S
multiplicity = np.left_shift(np.int32(1), (D[:, S] == 1).sum(axis=0))
assert multiplicity.sum() == comb(26, 12)

# A partner deletion leaves either a larger first occupied type, or one
# remaining vertex of the same first type. Both were processed earlier.
groups = []
for i in reversed(range(13)):
    for q in (1, 2):
        v = codes[q*w[i]::3*w[i]]
        groups.append((i, v[(size[v] <= 14) & (size[v] % 2 == 0)]))

def pm(F):
    p = np.zeros(N, dtype=np.int32)  # p <= 13!! for all states computed
    p[0] = 1
    for i, v in groups:
        out = np.zeros(len(v), dtype=np.int32)
        for j in range(i + 1, 13):
            if (i, j) in F:
                continue
            dj = D[j, v]
            m = dj != 0
            out[m] += dj[m] * p[v[m] - w[i] - w[j]]
        p[v] = out
    return p

def digits(s):
    return "".join(str(int(v)) for v in D[:, s])

def pair(i, j):
    return (min(i, j), max(i, j))

pairs = list(combinations(range(6), 2))
planted = sum(w[i] * (1 if i in (0, 3) else 2) for i in range(7))
print("12-set occupancies:", len(S), "labeled 12-sets:", int(multiplicity.sum()))
best = None
for family in ("K33", "prism"):
    E = {(i, j) for i, j in pairs
         if ((i//3 != j//3) if family == "K33" else
             (i//3 == j//3 or i % 3 == j % 3))}
    autos = [a for a in permutations(range(6))
             if {pair(a[i], a[j]) for i, j in E} == E]
    # Choose the external neighbor of x and unordered neighbors of y.
    # Permuting the three remaining assignments to c,d,e preserves the plant.
    todo = {(i, j, k) for i in range(6) for j, k in pairs if i not in (j, k)}
    tested = passed = 0
    histogram = {}
    while todo:
        i, j, k = min(todo)
        orbit = {(a[i], *pair(a[j], a[k])) for a in autos}
        assert orbit <= todo
        todo -= orbit
        weight = 6 * len(orbit)
        tested += weight
        attach = [i, j, k] + sorted(set(range(6)) - {i, j, k})
        F = {(u, v) for u in range(3) for v in range(3, 7) if (u, v) != (0, 3)}
        F |= {(u+7, v+7) for u, v in E}
        F |= {(u, z+7) for u, z in zip((0, 3, 3, 4, 5, 6), attach)}
        assert all(sum(u in edge for edge in F) == 4 for u in range(13))
        p = pm(F)
        assert p[planted] == p[planted-w[0]-w[3]] == 16
        ps, pc = p[S], p[C]
        bad = ps == 0
        tag = (family, tuple(attach), weight)
        if bad.any():
            failures = np.flatnonzero(bad & (pc > 0))
            example = None if not len(failures) else (
                digits(S[failures[0]]), int(pc[failures[0]]))
            print(tag, "bad occupancies/labeled sets:", int(bad.sum()),
                  int(multiplicity[bad].sum()), "unextendible example:", example)
            continue
        passed += weight
        forced = {}
        for u, v in combinations(range(13), 2):
            if (u, v) in F:
                continue
            single = S[(D[u, S] == 1) & (D[v, S] == 1) & (pc > 0)]
            hits = single[p[single] == p[single-w[u]-w[v]]]
            if len(hits):
                h = int(hits[0])
                forced[(u, v)] = (digits(h), int(p[h]), int(p[N-1-h]))
        missing = 52 - len(forced)
        histogram[missing] = histogram.get(missing, 0) + weight
        # Exact minimum over all labeled 12-sets after deleting one a--zi
        # copy edge, zi being the external neighbor of x.
        u, v = 1, 7+i
        both = (D[u, S] > 0) & (D[v, S] > 0)
        after = ps.copy()
        after[both] -= p[S[both]-w[u]-w[v]]
        print(tag, "min p12/p14:", int(ps.min()), int(pc.min()),
              "unforced:", missing, "min p12 after deleting a--z"+str(i)+":",
              int(after.min()), "planted complement:", int(p[N-1-planted]))
        if best is None or missing < best[0]:
            best = (missing, tag, {names[u]+"-"+names[v]: cert
                                   for (u, v), cert in forced.items()})
    assert tested == 360
    print(family, "labeled tested/passed:", tested, passed,
          "unforced histogram (labeled):", sorted(histogram.items()))
print("Best (unforced count, attachment data, forced-type witnesses"
      " [occupancy,p(S),p(complement)]):", best)
```
