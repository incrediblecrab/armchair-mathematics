```python
import numpy as np
from collections import Counter

n = 10
N = 1 << n
bits = np.array([1 << i for i in range(n)])
masks = np.arange(N)

# Bit 0 is the center; bits 1..9 form the three cyclic triples.
def gate(x):
    z = x & 1
    triples = [(x >> (1 + 3*j)) & 7 for j in range(3)]
    hit = any(triples[j] == (0 if z else 7)
              and triples[(j+1) % 3] not in (0, 7) for j in range(3))
    return (-1 if z else 1) * (-1 if hit else 1)

W = np.array([gate(x) for x in range(N)], dtype=np.int64)
for i in range(n):
    rows = W.reshape(-1, 2, 1 << i)
    a, b = rows[:, 0].copy(), rows[:, 1].copy()
    rows[:, 0], rows[:, 1] = a+b, a-b

assert W[0] == 0 and list(W[bits]) == [448] + [192]*9
assert sum(W*W) == N*N
unit = int(np.gcd.reduce(W))
print("Walsh numerator unit", unit, "scaled histogram", sorted(Counter(W//unit).items()))

V = masks[W == 0]
cases = Counter()
by_shear_type = {}
for i,j in [(None,None)] + [(i,j) for i in range(n) for j in range(n) if i != j]:
    B = bits.copy()
    if i is not None:
        B[i] ^= bits[j]
    masses = np.abs(W[V[:,None] ^ B[None,:]]) // unit
    active = np.count_nonzero(masses, axis=1)
    cases.update(map(int, active))
    typ = ('identity' if i is None else 'center changed' if i == 0 else
           'center added' if j == 0 else
           'within triple' if (i-1)//3 == (j-1)//3 else
           'forward' if ((j-1)//3 - (i-1)//3) % 3 == 1 else 'backward')
    rec = (tuple(sorted(Counter(map(int, active)).items())),
           tuple(sorted(Counter(int(x) for x in masses[active >= 8].sum(axis=1)).items())))
    if typ in by_shear_type:
        assert by_shear_type[typ] == rec
    by_shear_type[typ] = rec

print("balanced shifts per basis", len(V))
print("active singleton counts over all bases", sorted(cases.items()))
print("retained basis/shift pairs", sum(v for k,v in cases.items() if k >= 8))
for typ, (act, mass) in by_shear_type.items():
    print(typ, "active histogram", act, "retained total mass histogram", mass)
```
