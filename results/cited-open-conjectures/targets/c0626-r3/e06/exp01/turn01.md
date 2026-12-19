```python
import itertools
from collections import Counter
import numpy as np

# Coordinates: the five bridge usages (31,34,36,42,45), then the
# first row sum and first two column sums of the remaining 2x3 core.
caps = (8, 8, 5, 8, 8)
core = np.zeros((49, 9, 9, 9), dtype=bool)
core[0, 0, 0, 0] = True
for i, j in itertools.product(range(2), range(3)):
    shift = (int(i == 0), int(j == 0), int(j == 1))
    for _ in range(8):
        core[1:] |= np.roll(core[:-1], shift, axis=(1, 2, 3))

digits = np.array(list(itertools.product(range(3), repeat=8)), dtype=np.int16)
powers = 3 ** np.arange(7, -1, -1)
neg = ((-digits) % 3) @ powers
bridges = 3 * digits[:, :5]
remaining = 45 - bridges.sum(axis=1)
torsion = (bridges <= caps).all(axis=1) & core[
    remaining, 3*digits[:, 5], 3*digits[:, 6], 3*digits[:, 7]]
assert not torsion[0]
piv = (digits != 0).argmax(axis=1)
indices = np.arange(3**8)
lines = indices[(digits[indices, piv] == 1) & ~torsion & ~torsion[neg]]
print("attainable 3-torsion vectors:", torsion.sum(),
      "eligible projective points:", len(lines), flush=True)

# Unique RREF bases. A new basis row c is allowed precisely when its
# pivot column was zero and c+v is a hole for every v in the old span.
hole = ~torsion & ~torsion[neg]
by_piv = [lines[piv[lines] == p] for p in range(8)]
d4 = digits[:81, 4:]
smalladd = ((d4[:, None] + d4[None, :]) % 3) @ powers[4:]
def add(a, b):
    return 81 * smalladd[a//81, b//81] + smalladd[a%81, b%81]

planes = []
pairs = 0
for p, rows in enumerate(by_piv):
    for a in rows:
        for q in range(p+1, 8):
            if digits[a, q]:
                continue
            bs = by_piv[q]
            bs = bs[hole[add(a, bs)] & hole[add(neg[a], bs)]]
            pairs += len(bs)
            for b in bs:
                span = np.array([0, a, neg[a], b, neg[b], add(a,b),
                                 add(neg[a],b), add(a,neg[b]), add(neg[a],neg[b])])
                for r in range(q+1, 8):
                    if digits[a,r] or digits[b,r] or not len(by_piv[r]):
                        continue
                    cs = by_piv[r]
                    ok = hole[add(span[:,None], cs)].all(axis=0)
                    planes.extend((int(a), int(b), int(c)) for c in cs[ok])
print("eligible 2-planes:", pairs, "eligible 3-planes:", len(planes))
print("3-plane pivot histogram:", sorted(Counter(tuple(int(piv[x]) for x in P)
                                                     for P in planes).items()))
print("first RREF bases (big-endian ternary row codes):", planes[:12])
```
