```python
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from random import Random
import numpy as np
import sympy as sp

# Split the rational class algebra of W(F4) to identify the individual
# principal-series constituents, not just their Gram matrix.
A = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]], dtype=np.int16)
I = np.eye(4, dtype=np.int16)
S = [I - np.outer(A[:,i], I[i]) for i in range(4)]
W, inv, words, idx = [I], [I], [""], {I.tobytes():0}
for w, wi, word in zip(W, inv, words):
    for i, s in enumerate(S, 1):
        v = w @ s
        if v.tobytes() not in idx:
            idx[v.tobytes()] = len(W)
            W.append(v)
            inv.append(s @ wi)
            words.append(word + str(i))
W, inv = np.stack(W), np.stack(inv)
n = len(W)
assert n == 1152 and np.all(W @ inv == I)

cc = np.full(n, -1, dtype=int)
reps = []
for j in range(n):
    if cc[j] >= 0:
        continue
    c = len(reps)
    reps.append(j)
    cc[j] = c
    orbit = [j]
    for k in orbit:
        for s in S:
            u = idx[(s @ W[k] @ s).tobytes()]
            if cc[u] < 0:
                cc[u] = c
                orbit.append(u)
sizes = np.bincount(cc)
h = len(reps)
assert h == 25 and all(cc[idx[v.tobytes()]] == cc[i] for i,v in enumerate(inv))

# M[a,k,b] = coefficient at a representative of class k in K_a*K_b.
M = np.empty((h,h,h), dtype=np.int64)
for k,j in enumerate(reps):
    b = cc[[idx[v.tobytes()] for v in inv @ W[j]]]
    M[:,k,:] = np.bincount(h*cc+b, minlength=h*h).reshape(h,h)
assert np.array_equal(M[0], np.eye(h, dtype=int))

rng = Random(2402)
for trial in range(20):
    Z = np.tensordot([rng.randrange(-31,32) for _ in reps], M, axes=1)
    roots = sp.Matrix(Z.tolist()).charpoly().as_poly().ground_roots()
    if len(roots) == h:
        break
assert len(roots) == h and all(x.is_Integer for x in roots)
eigen = list(map(int, roots))
Z = Z.astype(object)
chars = []
for lam in eigen:
    v = np.eye(h, dtype=object)[:,0]
    den = 1
    for mu in eigen:
        if mu != lam:
            v = Z @ v - mu*v
            den *= lam-mu
    # Primitive central idempotent has coefficient d*chi(g^-1)/|W|.
    d2 = Q(n*v[0], den)
    d = isqrt(int(d2))
    assert d*d == d2
    chi = [Q(n*x, den*d) for x in v]
    assert all(x.denominator == 1 for x in chi)
    chars.append(list(map(int, chi)))
X = np.array(chars, dtype=np.int64)
assert np.array_equal((X*sizes) @ X.T, n*np.eye(h, dtype=int))

P = []
for k in range(4):
    pts = np.unique(W[:,:,k], axis=0).T
    P.append([np.all(W[j] @ pts == pts, axis=0).sum() for j in reps])
P = np.array(P, dtype=np.int64)
mult = (P*sizes) @ X.T
assert np.all(mult % n == 0)
mult //= n
assert np.all(mult >= 0) and np.array_equal(mult @ X, P)

# Choose short Weyl words whose character values, together with dimension,
# label the occurring irreducibles uniquely among ALL Weyl irreducibles.
used = np.flatnonzero(mult.sum(axis=0))
for k in range(h):
    lab = next((comb for comb in combinations(range(1,h),k)
                if all(sum(np.all(X[:,[0,*comb]] == X[i,[0,*comb]], axis=1)) == 1
                       for i in used)), None)
    if lab is not None:
        break
print("W-character labels: (dimension, values on words",
      [words[reps[j]] for j in lab], ")")
for i in sorted(used, key=lambda i: tuple(X[i,[0,*lab]])):
    print(tuple(map(int,X[i,[0,*lab]])), "multiplicities", tuple(map(int,mult[:,i])))
print("verified Weyl degrees", tuple(map(int,mult @ X[:,0])))

for group, order, degrees, deltas in [
    ("F4(2)", 3311126603366400, [69615,3132675,3132675,69615],
     [Q(676499,1461915),Q(4420532,7309575),Q(4420532,7309575),Q(676499,1461915)]),
    ("simple 2E6(2)", 229597439051324561817600//3,
     [3968055,1178512335,3535537005,23108085],
     [Q(268812769,509233725),Q(1032029582,1527701175),
      Q(1032029582,1527701175),Q(29541038,53918865)])]:
    for j,(degree,delta) in enumerate(zip(degrees,deltas), 1):
        count = order*delta
        assert count.denominator == 1 and order % degree == 0
        print(group, "omit", j, "degree", degree, "derangements", count,
              "of", order, "margin", delta-Q(89,325))
```
