```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Independent q=8 check: recover the ordinary zero-class multiplicities
# and centralizer orders, not just their aggregate maximal-torus weights.
u, q = 2, 8
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
Ai = np.array(sp.Matrix(A).inv().tolist(), dtype=np.int64)
assert np.array_equal(A @ Ai, I)
S = [I - np.outer(I[i], A[i]) for i in range(4)]
D = I[::-1] @ np.diag([1,1,2,2])
W = [I]
seen = {I.tobytes()}
for w in W:
    for s in S:
        z = w @ s
        if z.tobytes() not in seen:
            W.append(z)
            seen.add(z.tobytes())
W = np.stack(W)
WD = W @ D
assert len(W) == 1152

roots = {tuple(a) for a in A}
todo = list(roots)
for a in todo:
    for s in S:
        b = tuple(np.array(a) @ s)
        if b not in roots:
            roots.add(b)
            todo.append(b)
R = np.array([a for a in roots if np.all(np.array(a) @ Ai >= 0)])
assert len(roots) == 48 and len(R) == 24

def twisted_class(h):
    orbit = [h]
    keys = {h.tobytes()}
    for x in orbit:
        for s in S:
            y = s @ x @ s
            if y.tobytes() not in keys:
                keys.add(y.tobytes())
                orbit.append(y)
    return keys

good = twisted_class(D) | twisted_class(S[0] @ D)
remaining = {z.tobytes(): z for z in WD}
mass, fixes = Counter(), set()
while remaining:
    key,h = remaining.popitem()
    cl = twisted_class(h)
    for k in cl:
        remaining.pop(k,None)
    B = sp.Matrix(u*h-I)
    n = abs(int(B.det()))
    H = hermite_normal_form(B)
    M = np.array((n*B.inv()).tolist(),dtype=np.int64)
    assert np.array_equal((u*h-I) @ M,n*I)
    # A semisimple class is an F-stable W-orbit in the algebraic
    # torus. Canonicalize by exact element order and least numerator.
    for k in product(*(range(int(H[i,i])) for i in range(4))):
        x = (M @ k) % n
        g = gcd(n,*map(int,x))
        e = n//g
        orbit = (W @ (x//g)) % e
        idx = np.argmin(orbit @ [e**3,e**2,e,1])
        a = (e,tuple(map(int,orbit[idx])))
        mass[a] += Fraction(len(cl),1152*n)
        if key in good:
            fixes.add(a)
assert len(mass) == q*q and sum(mass.values()) == 1

strata, zeros = Counter(), Counter()
sz = q*q*(q*q+1)*(q-1)
for a,torus_mass in mass.items():
    e,coords = a
    x = np.array(coords)
    pos = R[(R @ x) % e == 0]
    r = len(pos)
    Cw = W[np.all((W @ x-x) % e == 0,axis=1)]
    # Choose the rational Borel of the connected centralizer by
    # requiring that h preserve its positive roots. Bruhat then gives
    # |C|=|T_B|*|U|*sum_{w in W_C^h} (sqrt(q))^length_C(w).
    hs = WD[np.all((u*(WD @ x)-x) % e == 0,axis=1)]
    borel = [h for h in hs if np.all(pos @ h @ Ai >= 0)]
    assert len(borel) == 1 and r % 2 == 0
    h, = borel
    wf = Cw[np.all(Cw @ h == h @ Cw,axis=(1,2))]
    lengths = [int(np.all(pos @ w @ Ai <= 0,axis=1).sum()) for w in wf]
    assert all(l % 2 == 0 for l in lengths)
    ppart = q**(r//2)
    C = abs(int(sp.Matrix(u*h-I).det()))*ppart*sum(q**(l//2) for l in lengths)
    # Steinberg's unipotent count gives an independent mass for all
    # elements with semisimple part conjugate to x.
    assert torus_mass == Fraction(ppart**2,C)
    assert (a not in fixes) == (gcd(e,5*13*19*37*109)>1)
    if a in fixes:
        continue
    strata[e,len(Cw),ppart,C] += 1
    if r == 0:
        terms = [(e,C,1)]
    else:
        # B2 with long and short roots interchanged gives Sz(q).
        # Its unipotent classes: identity, one involution class and
        # two order-four classes, with centralizers |Sz|, q^2, 2q.
        assert r == 4 and len(Cw) == 8 and ppart == q*q
        t,rem = divmod(C,sz)
        assert rem == 0
        terms = [(e,C,1),(2*e,t*q*q,1),(4*e,t*2*q,2)]
    assert sum(Fraction(m,c) for _,c,m in terms) == torus_mass
    for order,c,m in terms:
        zeros[order,c] += m

print("Deranging semisimple strata: (odd order, |W_x|, |C|_2, |C|): multiplicity")
for row in sorted(strata.items()):
    print(*row)
print("Ordinary zero classes: (element order, centralizer order): multiplicity")
for row in sorted(zeros.items()):
    print(*row)
d = sum(Fraction(m,c) for (order,c),m in zeros.items())
N = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
assert d == 1-sum(mass[a] for a in fixes) == Fraction(200343287,323749075)
print("zero classes, delta, derangements, group order, 325a-89b:",
      sum(zeros.values()),d,d*N,N,325*d.numerator-89*d.denominator)

# A short uniform comparison using only three rows of the generic
# computation: each indicated deranging torus fraction increases
# for u>=2. The two multiplicity-96 torus orders are at least 37.
v = sp.Symbol("v")
for sign in (-1,1):
    z = v+2
    T = 4*z**4+sign*4*z**3+2*z**2+sign*2*z+1
    assert min(sp.Poly(T-37,v).all_coeffs()) >= 0
lower = 2*Fraction(96,1152)*Fraction(36,37)+Fraction(192,1152)*Fraction(54,57)
print("uniform three-torus lower bound, excess:",lower,lower-Fraction(89,325))
```
