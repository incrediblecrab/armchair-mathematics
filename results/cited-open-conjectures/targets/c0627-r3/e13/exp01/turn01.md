```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

# Residue i represents (i % 3, i // 3). Translating by -t changes a
# missing four-sum t to 0, since 4 = 1 mod 3.
P = [(i % 3, i // 3) for i in range(9)]
def enc(x, y):
    return x % 3 + 3 * (y % 3)

# Counts can be capped at four without changing the four-sum test.
hole = np.ones((5,) * 9, dtype=bool)
patterns = 0
for Q in combinations_with_replacement(range(9), 4):
    if enc(sum(P[i][0] for i in Q), sum(P[i][1] for i in Q)) == 0:
        c = Counter(Q)
        hole[tuple(slice(c[i], None) for i in range(9))] = False
        patterns += 1

bars = np.array(list(combinations(range(23), 8)), dtype=np.int8)
profiles = np.diff(np.pad(bars, ((0, 0), (1, 1)),
                          constant_values=((-1, 23), (-1, 23))), axis=1) - 1
assert profiles.shape == (490314, 9) and np.all(profiles.sum(axis=1) == 15)
bad = profiles[hole[tuple(np.minimum(profiles, 4).T)]]

lines = [[i for i, (x, y) in enumerate(P) if (a*x + b*y) % 3 == c]
         for a, b in [(1, 0), (0, 1), (1, 1), (1, 2)] for c in range(3)]
line_mass = bad[:, lines].sum(axis=2).max(axis=1)
support = (bad > 0).sum(axis=1)
print("four-term zero patterns:", patterns)
print("all profiles:", len(profiles), "missing target 0:", len(bad),
      "labelled (profile, missing target) pairs:", 9 * len(bad))
print("missing-zero profiles by (largest line mass, support size):",
      sorted(Counter(zip(line_mass.tolist(), support.tolist())).items()))

# GL(2,3) preserves the normalized target. Keep the spare doubled
# site's residue marked as well; its two indexed copies belong to R.
perms = np.array([[enc(a*x+b*y, c*x+d*y) for x,y in P]
                  for a,b,c,d in product(range(3), repeat=4)
                  if (a*d-b*c) % 3], dtype=np.intp)
assert len(perms) == 48
seen = set()
orbits = Counter()
marked = 0
for row in bad:
    r = tuple(map(int, row))
    for j in np.flatnonzero(row >= 2).tolist():
        marked += 1
        if (r, j) in seen:
            continue
        orb = {(tuple(z.tolist()), int(np.flatnonzero(p == j)[0]))
               for p, z in zip(perms, row[perms])}
        seen.update(orb)
        orbits[len(orb)] += 1
assert len(seen) == marked
print("normalized marked (R, spare double) cases:", marked,
      "GL-orbits:", sum(orbits.values()), "by orbit size:", sorted(orbits.items()))
print("least line concentration:", int(line_mass.min()),
      "example R:", bad[np.argmin(line_mass)].tolist())
```
