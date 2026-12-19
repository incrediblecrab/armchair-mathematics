```python
from collections import Counter
from fractions import Fraction
from itertools import permutations
from shutil import which
import numpy as np
import sympy as sp

# Cocharacter lattice of F4; the Ree endomorphism is u*D, with D^2=2I.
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
v = S[0] @ S[3]   # outer A1 x A1, interchanged by F: derived Levi SL2(q)
perms = [(p, (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)))
         for p in permutations(range(4))]

def fixed_torus(B, n):
    # ker(B-I) on (Q/Z)^4, represented with common denominator n.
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

def run(u):
    q, F = 2*u*u, u*D
    n = q*q-1
    split, other = (fixed_torus(b @ F, n) for b in (I, v))
    assert (len(split),len(other)) == ((q-1)**2, q*q-1)
    pending = split | other
    B = W @ F - I
    dets = np.abs(sum(sign*np.prod(B[:,range(4),p], axis=1)
                      for p,sign in perms))
    num_w = Counter(map(int,dets))
    by_type = Counter()
    # Quokka-set torus formula: for a geometric semisimple orbit W*x,
    # its mass is sum_{w: wFx=x} 1/|T_w|, divided by |Stab_W(x)|.
    # All unipotent parts are included: C_P(x) is a rational parabolic
    # of the connected C_G(x), hence contains a Sylow 2-subgroup.
    while pending:
        x = np.array(pending.pop(), dtype=np.int64)
        orbit = (W @ x) % n
        pending.difference_update(map(tuple, orbit))
        k = int(((orbit == x).all(axis=1)).sum())
        ds = dets[((B @ x) % n == 0).all(axis=1)]
        assert len(ds) == k
        by_type[tuple(sorted(Counter(map(int,ds)).items()))] += 1
    fixed = Fraction()
    weights = Counter()
    for typ, mult in sorted(by_type.items()):
        k = sum(c for d,c in typ)
        for d,c in typ:
            weights[d] += Fraction(mult*c,k*d)
        fixed += mult*sum(Fraction(c,k*d) for d,c in typ)
    delta = 1-fixed
    order = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    degree = (q*q+1)*(q**3+1)*(q**6+1)
    assert order//degree == q**12*(q-1)**2*(q+1)
    print("q, degree, delta, 325a-89b:", q, degree, delta,
          325*delta.numerator-89*delta.denominator)
    print("derangements, group order:", delta*order, order)
    print("Levi-fused semisimple types (torus orders and frequencies, number of classes):")
    for item in sorted(by_type.items()):
        print(item)
    print("torus order, Weyl multiplicity, derangement mass:")
    for d,c in sorted(num_w.items()):
        print(d, c, Fraction(c,len(W))-weights[d])
    assert sum(Fraction(c,len(W))-weights[d] for d,c in num_w.items()) == delta

print("Local character-table tools:", {p:which(p) for p in ("gap","julia","sage")})
for u in (1,2,4):
    run(u)
```
