```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np

I = np.arange(1024)
bits = 1 << np.arange(10)
z = I & 1
trip = [(I >> (1 + 3*j)) & 7 for j in range(3)]
hit = np.logical_or.reduce([(trip[j] == 7*(1-z)) &
                            (trip[(j+1)%3] != 0) & (trip[(j+1)%3] != 7)
                            for j in range(3)])
W = (1-2*z)*(1-2*hit)
for i in range(10):
    r = W.reshape(-1, 2, 1 << i)
    a, b = r[:,0].copy(), r[:,1].copy()
    r[:,0], r[:,1] = a+b, a-b
assert np.all(W % 64 == 0)
W //= 64                         # Fourier coefficients are now W/16
V = I[W == 0]
pc = np.array([s.bit_count() for s in range(1024)])
pairs = [(i,j,(1<<i)|(1<<j)) for i,j in combinations(range(10), 2)]

def row_bound(A,B,l,h):
    # Exact supremum for t >= 1 of (A+B*t)^2 / (256*(l+h*t^2)).
    assert h and A > 0
    if B*l <= A*h:
        return Fraction((A+B)**2, 256*(l+h))
    return (Fraction(A*A,l) + Fraction(B*B,h)) / 256

worst = Fraction(0)
types, failures, retained_shifts, small_over_one = Counter(), Counter(), Counter(), Counter()
cert_counts = Counter()
for i,j in [(None,None)] + [(i,j) for i in range(10) for j in range(10) if i != j]:
    # The shear J -> J xor (bit_j if bit_i is present else 0) is involutive.
    phi = I.copy() if i is None else I ^ (((I >> i) & 1) << j)
    masses = np.abs(W[V[:,None] ^ phi[bits]])
    active = np.count_nonzero(masses, axis=1)
    small_over_one.update((int(k),int(s)) for k,s in
                          zip(active,masses.sum(axis=1)) if k < 8 and s > 16)
    for idx in np.flatnonzero(active >= 8):
        v = int(V[idx])
        retained_shifts[v] += 1
        support = I[W[v ^ phi] != 0]
        u = masses[idx]
        for p,q,H in pairs:
            B = int(u[p] + u[q])
            A = int(u.sum()) - B
            heavy = pc[support & H]
            light = pc[support] - heavy
            L = tuple(int(light[heavy == h].max(initial=-1)) for h in range(3))
            profile = (A,B,L)
            types[profile] += 1
            ub,l,h = min((row_bound(A,B,L[h],h),L[h],h)
                         for h in (1,2) if L[h] >= 0)
            cert_counts[(l,h)] += 1
            if ub > worst:
                worst, witness = ub, (i,j,v,p,q,profile)
            if ub >= 1:
                failures[profile] += 1

print("retained shifts", retained_shifts, "heavy-pair cases", sum(types.values()),
      "distinct (A,B,L) profiles", len(types))
for profile, count in sorted(types.items()):
    print(profile, count)
print("chosen certifying rows (light,heavy)", sorted(cert_counts.items()))
print("worst single-row upper bound on squared ratio", worst, "witness", witness)
print("profiles not excluded by a single row", failures)
print("skipped cases with singleton mass > 1, by (active,mass numerator)",
      sorted(small_over_one.items()))
```
