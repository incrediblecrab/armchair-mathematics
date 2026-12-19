```python
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd, prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(I[i], A[i]) for i in range(4)]
D = I[::-1] @ np.diag([1,1,2,2])
assert np.array_equal(D @ D, 2*I)
assert all(np.array_equal(D @ S[i], S[3-i] @ D) for i in range(4))
W = [I]
seen = {I.tobytes()}
for w in W:
    for s in S:
        z = w @ s
        if z.tobytes() not in seen:
            W.append(z)
            seen.add(z.tobytes())
W = np.stack(W)
assert len(W) == 1152
perms = [(p, (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
         for p in permutations(range(4))]

# Rational tori in the outer-node Levi: F swaps 0 and 3. The two
# twisted classes in <s0,s3> are {1,s0*s3} and {s0,s3}, not 1 and s0*s3.
levi_reps = (I,S[0])
torus_reps = []
pending = {x.tobytes():x for x in W @ D}
while pending:
    _, h = pending.popitem()
    orbit = [h]
    found = {h.tobytes()}
    for x in orbit:
        for s in S:
            y = s @ x @ s
            key = y.tobytes()
            if key not in found:
                found.add(key)
                pending.pop(key,None)
                orbit.append(y)
    torus_reps.append((h,len(orbit)))
assert sum(c for h,c in torus_reps) == 1152

def fixed_torus(B,n):
    H = sp.Matrix(B-I)
    M = n*H.inv()
    assert all(x.is_Integer for x in M)
    gens = np.array(M.tolist(), dtype=np.int64).T
    pts, todo = {(0,0,0,0)}, [(0,0,0,0)]
    for x in todo:
        for y in (gens + x) % n:
            t = tuple(map(int,y))
            if t not in pts:
                pts.add(t)
                todo.append(t)
    assert len(pts) == abs(H.det())
    return pts

def line_degrees(q):
    # The five eigenspaces of the line graph are its five constituents:
    # this rank-five action has five distinct adjacency eigenvalues.
    s,t = q,q*q
    k = (s+1)*t
    b,c = [k,s*t,s*t,s*t,0], [0,1,1,1,s+1]
    M = sp.zeros(5)
    for i in range(5):
        M[i,i] = k-b[i]-c[i]
        if i<4: M[i,i+1] = b[i]
        if i>0: M[i,i-1] = c[i]
    n = (q*q+1)*(q**3+1)*(q**6+1)
    ev = sorted(M.eigenvals())
    assert len(ev) == 5
    ds = sp.Matrix([[x**i for x in ev] for i in range(5)]).inv() * sp.Matrix(
        [n*(M**i)[0,0] for i in range(5)])
    assert sum(ds) == n and all(d.is_Integer and d>0 for d in ds)
    return list(ds)

def run(u):
    q,F = 2*u*u,u*D
    n = q*q-1
    split,other = (fixed_torus(b @ F,n) for b in levi_reps)
    assert (len(split),len(other)) == ((q-1)**2,q*q-1)
    pending = split | other
    B = W @ F - I
    dets = np.abs(sum(sign*np.prod(B[:,range(4),p],axis=1)
                      for p,sign in perms))
    num_w = Counter(map(int,dets))
    by_type = Counter()
    while pending:
        x = np.array(pending.pop(),dtype=np.int64)
        orbit = (W @ x) % n
        pending.difference_update(map(tuple,orbit))
        k = int(((orbit == x).all(axis=1)).sum())
        ds = dets[((B @ x) % n == 0).all(axis=1)]
        assert len(ds) == k
        by_type[tuple(sorted(Counter(map(int,ds)).items()))] += 1
    # Rational torus averaging: each orbit's nonderangement mass includes
    # all unipotent parts (the rational centralizer parabolic contains a
    # Sylow 2-subgroup of the connected semisimple centralizer).
    fixed = Fraction()
    weights = Counter()
    for typ,mult in by_type.items():
        k = sum(c for d,c in typ)
        for d,c in typ:
            weights[d] += Fraction(mult*c,k*d)
        fixed += mult*sum(Fraction(c,k*d) for d,c in typ)
    delta = 1-fixed
    order = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    degree = (q*q+1)*(q**3+1)*(q**6+1)
    assert order//degree == q**12*(q-1)**2*(q+1)
    assert (delta*order).denominator == 1
    print("q, degree, five degrees:",q,degree,line_degrees(q))
    print("delta, 325a-89b, derangements, group order:",
          delta,325*delta.numerator-89*delta.denominator,delta*order,order)
    print("Levi-fused semisimple types (torus orders/frequencies, orbit multiplicity):")
    for item in sorted(by_type.items()): print(item)
    print("torus order, Weyl multiplicity, exact derangement mass:")
    for d,c in sorted(num_w.items()):
        print(d,c,Fraction(c,len(W))-weights[d])
    assert sum(Fraction(c,len(W))-weights[d] for d,c in num_w.items()) == delta
    lower = Fraction()
    for h,c in torus_reps:
        ds = [abs(int(x)) for x in smith_normal_form(
            sp.Matrix(u*h-I),domain=sp.ZZ).diagonal()]
        lower += Fraction(c,1152)*(1-Fraction(prod(gcd(n,d) for d in ds),prod(ds)))
    assert lower <= delta
    print("lower bound from orders not dividing q^2-1 alone:", lower, flush=True)

for u in (1,2,4): run(u)
```
