```python
from fractions import Fraction
from itertools import product
from math import isqrt
from sympy import ZZ
from sympy.polys.rings import ring

S = (0, 3, 4, 10, 13)
R, u = ring("u", ZZ)
rows = ((120, 40, 10, 28), (156, 52, 13, 40))

def two(X, Z, B, H):
    return (X*X-B*H*Z*Z)**2, 4*X*Z*(X-B*Z)*(X-H*Z)

def three(X, Z, B, H):
    a, b = -B-H, B*H
    d = 3*X**4+4*a*X**3*Z+6*b*X**2*Z**2-b*b*Z**4
    v = X**6+2*a*X**5*Z+5*b*X**4*Z**2-5*b*b*X**2*Z**4-2*a*b*b*X*Z**5-b**3*Z**6
    return X*d*d-8*X*(X-B*Z)*(X-H*Z)*v, Z*d*d

def slope_cover(p):
    # A primitive pair has a unit among A+iQ, so its common square
    # class can be represented by a unit. Check both projective charts.
    n = 8 if p == 2 else p*p
    sq = {j*j % n for j in range(n)}
    units = (1, 3, 5, 7) if p == 2 else (
        1, next(j for j in range(2, p) if pow(j, (p-1)//2, p) != 1))
    depth = 8 if p == 2 else p
    allowed = set()
    for a, q in [(1,j) for j in range(n)] + [(j,1) for j in range(0,n,p)]:
        if any(all(c*(a+i*q) % n in sq for i in S) for c in units):
            assert a == 1
            allowed.add(q % depth)
    return depth, sorted(allowed)

def evaluate_mod(f, s, p):
    return sum(int(c)*pow(s, i, p) for (i,), c in f.items()) % p

def content12(row, p, residue, step):
    K,C,B,H = row
    X,Z = C+K*(residue+step*u), R.one
    v = 0
    for m,op in ((2,two),(2,two),(3,three)):
        X,Z = op(X,Z,B,H)
        v *= m*m
        while all(c % p == 0 for f in (X,Z) for c in f.values()):
            X,Z = X.quo_ground(p), Z.quo_ground(p)
            v += 1
    # A primitive, nonsingular result on every specialization certifies
    # the exact raw [12] content and that no later doubling adds content.
    for s in range(p):
        x,z = evaluate_mod(X,s,p), evaluate_mod(Z,s,p)
        assert any(c % p for c in two(x,z,B,H)), (row,p,residue,s,x,z)
    return v

expected = {2:(216,216), 3:(108,120), 5:(72,0), 7:(0,0), 13:(0,72)}
for p, goal in expected.items():
    step, residues = slope_cover(p)
    for t in residues:
        vs = tuple(content12(row,p,t,step) for row in rows)
        assert vs == goal
        print("prime",p,"q/a =",t,"mod",step,"raw [12] contents (valuations)",vs,
              "normalized corrections",tuple(str(Fraction(v,144)) for v in vs))

p = 11
pts = []
for r in product(range(p), repeat=4):
    allr = (1,) + r
    t = (r[0]**2-1)*pow(3,-1,p) % p
    if all((y*y-1-i*t)%p==0 for y,i in zip(allr,S)):
        pts.append((t,allr))
assert not any(all(c*i % p in {j*j % p for j in range(p)} for i in S)
               for c in range(1,p))
print("all finite-field disks at 11:",{t:sum(v==t for v,_ in pts) for t,_ in pts})
print("benchmark index/root certificate:",[(i,isqrt(1+24*i)) for i in range(57)
                                           if isqrt(1+24*i)**2==1+24*i])
```
