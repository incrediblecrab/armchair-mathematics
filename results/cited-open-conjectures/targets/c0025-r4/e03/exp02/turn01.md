```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import gcd
import numpy as np
from sympy import Matrix

# Cocharacter lattice of simply connected D4, in simple coroot coordinates.
I = np.eye(4, dtype=int)
A = np.array([[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]])
key = lambda m: tuple(map(int, m.flat))
S = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)
Wlist, seen = [I], {key(I)}
for w in Wlist:
    for s in S:
        v = w @ s
        if key(v) not in seen:
            Wlist.append(v)
            seen.add(key(v))
W = np.array(Wlist)
assert len(W) == 192
tau = I[:, [2,1,3,0]]
coset = W @ tau
roots = np.array(sorted({tuple(w[:,0]) for w in W}))
pos = roots[np.all(roots >= 0, axis=1)]
assert len(pos) == 12

# One representative of each W-conjugacy class in W*tau.
seen, reps = set(), []
Winv = np.array([np.array(Matrix(w).inv()).astype(int) for w in W])
for r in coset:
    if key(r) not in seen:
        reps.append(r)
        seen.update(key(v) for v in W @ r @ Winv)
assert len(reps) == 7

def run(q):
    @cache
    def torus(rkey):
        r = np.array(rkey).reshape(4,4)
        B = Matrix(q*r-I)
        d = abs(int(B.det()))
        gens = np.array(B.adjugate()).astype(int).T
        zero = (0,0,0,0)
        pts, have = [zero], {zero}
        for v in pts:
            for a in (gens+v) % d:
                t = tuple(a)
                if t not in have:
                    pts.append(t)
                    have.add(t)
        assert len(pts) == d
        return d, np.array(pts)

    @cache
    def structure(mask, rk):
        r = np.array(rk).reshape(4,4)
        P = pos[list(mask)] if mask else np.empty((0,4),dtype=int)
        # r preserves P. Bruhat decomposition in the semisimple centralizer.
        Hweyl = {key(I): I}
        queue = [I]
        refs = [I - np.outer(a,a@A) for a in P]
        for w in queue:
            for s in refs:
                v = w @ s
                if key(v) not in Hweyl:
                    Hweyl[key(v)] = v
                    queue.append(v)
        poly = 0
        for w in queue:
            if np.array_equal(w@r,r@w):
                length = int(np.sum(np.all(P@w.T <= 0,axis=1)))
                poly += q**length
        d, T = torus(rk)
        center = int(np.sum(np.all((T @ A @ P.T) % d == 0,axis=1)))
        return d*q**len(P)*poly, center

    done, rows = set(), Counter()
    for r in reps:
        d0, T = torus(key(r))
        for v in T:
            k = gcd(d0, *map(int,v))
            d, x = d0//k, v//k
            if (d,*x) in done:
                continue
            done.update((d,*y) for y in (W@x)%d)
            mask = tuple(np.flatnonzero((pos@A@x)%d == 0))
            P = pos[list(mask)] if mask else np.empty((0,4),dtype=int)
            for h in coset[np.all((q*(coset@x)-x)%d == 0,axis=1)]:
                if np.all(P @ h.T >= 0):
                    break
            else:
                raise ArithmeticError("no Frobenius preserving a positive system")
            c, z = structure(mask,key(h))
            rows[len(P),c,z] += 1
    assert sum(rows.values()) == q**4
    # Steinberg's count: q^(2N) unipotents in each connected
    # semisimple centralizer, including the identity unipotent.
    mass = sum(Fraction(m*q**(2*n),c) for (n,c,z),m in rows.items())
    assert mass == 1
    print("q =",q,"semisimple classes =",sum(rows.values()),"unrestricted mass =",mass)
    for (n,c,z),m in sorted(rows.items()):
        print("positive roots, |C(s)|, |Z_alg(C(s))^F|, multiplicity:",n,c,z,m)
    regular = sum(Fraction(m,c) for (n,c,z),m in rows.items() if not n and c%2)
    print("regular semisimple odd-centralizer subtotal:",regular,
          "gap over target:",regular-Fraction(89,325))

for q in (3,5):
    run(q)
```
