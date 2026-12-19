```python
from fractions import Fraction
from itertools import product
import numpy as np

# F_25 = F_5[s]/(s^2-2), encoding a+b*s as a+5*b.
F = np.arange(25)
a, b = F[:, None] % 5, F[:, None] // 5
c, d = a.T, b.T
add = (a+c) % 5 + 5*((b+d) % 5)
mul = (a*c+2*b*d) % 5 + 5*((a*d+b*c) % 5)
bar = F % 5 + 5*((-(F//5)) % 5)
neg = (-F) % 5 + 5*((-(F//5)) % 5)
inv = (mul == 1).argmax(axis=1)
assert np.all(mul[F[1:], inv[1:]] == 1)

# Witt form h(v,v) = x*bar(z) + y*bar(y) + z*bar(x).
points = np.array([(x,y,1) for x,y in product(F, repeat=2)]
                  + [(x,1,0) for x in F] + [(1,0,0)])
x,y,z = points.T
iso = add[add[mul[x,bar[z]], mul[y,bar[y]]], mul[z,bar[x]]] == 0
niso = int(iso.sum())
x,y,z = points[np.argsort(~iso, kind="stable")].T
line = np.full(25**3, -1, dtype=np.int32)
ids = np.arange(len(x), dtype=np.int32)
for t in F[1:]:
    line[mul[t,x] + 25*mul[t,y] + 625*mul[t,z]] = ids
assert (line[1:] >= 0).all()

def project(X, Y, Z):
    return line[X + 25*Y + 625*Z]

# Upper unitriangular isometries, determinant-one diagonal isometries,
# and the isometry swapping the two isotropic coordinate lines.
U = np.array([
    project(add[add[x, mul[neg[bar[u]],y]], mul[v,z]], add[y,mul[u,z]], z)
    for u,v in product(F, repeat=2)
    if add[add[v,bar[v]],mul[u,bar[u]]] == 0
])
A = np.unique([
    project(mul[t,x], mul[mul[bar[t],inv[t]],y], mul[inv[bar[t]],z])
    for t in F[1:]
], axis=0)
w = project(z, neg[y], x)

# B fixes <(1,0,0)>; R sends it to each isotropic line exactly once.
B = np.concatenate([U[:,diag] for diag in A])
R = np.vstack((ids, U[:,w]))
e = project(1,0,0)
assert len(np.unique(B, axis=0)) == len(B) and np.all(B[:,e] == e)
assert sorted(R[:,e]) == list(range(niso))
order = len(B)*len(R)
assert order == 5**3 * (5**3+1) * (5**2-1) // 3

# r*b fixes P precisely when b(P) = r^(-1)(P).
counts = np.zeros(3, dtype=np.int64)
fixed_sums = np.zeros(2, dtype=np.int64)
for rinv in np.argsort(R, axis=1):
    fixed = B == rinv
    fi = fixed[:,:niso].sum(axis=1)
    fn = fixed[:,niso:].sum(axis=1)
    counts += [(fi == 0).sum(), (fn == 0).sum(), ((fi == 0) & (fn == 0)).sum()]
    fixed_sums += [fi.sum(), fn.sum()]
assert tuple(fixed_sums) == (order, order)
print("q=5 degrees:", niso, len(x)-niso, "PSU order:", order)
for name, count in zip(("miss isotropic", "miss nonsingular", "miss both"), counts):
    print(name, int(count), Fraction(int(count), order))

# Independently enumerate Frobenius orbits of exponents in the SU torus.
for q in (5, 8, 11, 17, 23, 32):
    T = q*q-q+1
    orbits = {tuple(sorted({k, k*q**2 % T, k*q**4 % T})) for k in range(T)}
    scalars = sum(len(o) == 1 for o in orbits)
    cubics = sum(len(o) == 3 for o in orbits)
    assert scalars == 3 and scalars + 3*cubics == T
    print("q, T, scalar orbits, cubic orbits, common mass:",
          q, T, scalars, cubics, Fraction(cubics,T))
print("endpoint margin:", Fraction(2,7)-Fraction(89,325))
```
