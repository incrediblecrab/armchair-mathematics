```python
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup
from collections import Counter
from itertools import combinations
from math import lcm
import random

# Integer coordinates have squared norm y.y/8.  Fix v of norm 6.
I = np.eye(24, dtype=np.int64)
v = np.ones(24, dtype=np.int64)
v[23] = 5
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
cb = [(poly << i) | (1 << 23) for i in range(12)]
code = [0]
for b in cb:
    code += [w ^ b for w in code]
octads = [w for w in code if w.bit_count() == 8]
bits = lambda w: np.array([(w >> i) & 1 for i in range(24)], dtype=np.int64)
assert len(octads) == 759
T = (1 << 23) | 7
tets = [T] + [o ^ T for o in octads if o & T == T]
assert len(tets) == 6 and sum(tets) == 2**24-1

# Twice the sextet isometry, with a sign reversal on one tetrad.
S = 2*I.copy()
for tet in tets:
    z = bits(tet)
    S -= np.outer(z,z)
S[bits(T).astype(bool)] *= -1
assert np.array_equal(S@S,4*I)
def mob(x):
    a,b = (-2,-3) if x == 23 else (-2*x+4,-3*x+4)
    return 23 if b % 23 == 0 else a * pow(b,-1,23) % 23
P = I[:,[mob(i) for i in range(24)]]
u = S@v//2
assert np.array_equal(abs(P@u),abs(u))
D = np.diag(u//(P@u))
# All matrices in gens are scaled by four.
gens = [4*I[:,[(i+1)%23 for i in range(23)]+[23]],
        4*I[:,[(2*i)%23 for i in range(23)]+[23]], S@D@P@S]

# The 276 lines are represented by 2x-v, with x minimal and (x,v)=3.
X = np.array([4*(I[23]+I[i]) for i in range(23)] +
             [2*bits(o) for o in sorted(octads) if o >> 23])
L = 2*X-v
assert len(L) == 276 and set(np.unique(abs(L@L.T))) == {16,80}
lookup = {tuple(sign*z):i for i,z in enumerate(L) for sign in (-1,1)}
def lineperm(g):
    a = L@g.T
    assert not np.any(a%4)
    return np.array([lookup[tuple(z)] for z in a//4], dtype=np.int32)
pg = [lineperm(g) for g in gens]
H = PermutationGroup([Permutation(p.tolist()) for p in pg])
print("permutation group order",H.order(), "expected",495766656000,flush=True)
assert H.order() == 495766656000

# Lattice basis and integral isometries; reduce only after changing basis.
cols = [v,8*I[23]]+[4*(I[i]-I[23]) for i in range(23)]+[2*bits(b) for b in cb]
B = hermite_normal_form(sp.Matrix(np.array(cols).T))
assert abs(B.det()) == 8**12
def modmat(g):
    a = B.inv()*sp.Matrix(g)*B/4
    assert all(x.is_Integer for x in a)
    return np.array(a,dtype=np.int64).astype(np.uint8)%2
mg = [modmat(g) for g in gens]
Gm = np.array(B.T*B/8,dtype=np.int64)
def fixed_count(m):
    rows = (m ^ np.eye(24,dtype=np.uint8)).copy()
    piv = []
    for j in range(24):
        r = len(piv)
        opts = np.flatnonzero(rows[r:,j])
        if not len(opts): continue
        k = r+opts[0]
        rows[[r,k]] = rows[[k,r]]
        mask = rows[:,j].astype(bool)
        mask[r] = False
        rows[mask] ^= rows[r]
        piv.append(j)
    free = sorted(set(range(24))-set(piv))
    e = np.eye(24,dtype=np.int64)[free]
    e[:,piv] = rows[:len(piv),free].T
    # Character sum of the restricted binary quadratic form.
    a = e@Gm@e.T
    q = list(np.diag(a)//2%2)
    a = a%2
    scale = 1
    while np.any(a):
        i,j = np.argwhere(a)[0]
        keep = [k for k in range(len(q)) if k not in (i,j)]
        s,t = a[keep,j],a[keep,i]
        scale *= -2 if q[i] and q[j] else 2
        q = ((np.array(q)[keep]+s*q[i]+t*q[j]+s*t)%2).tolist()
        a = (a[np.ix_(keep,keep)]+np.outer(s,t)+np.outer(t,s))%2
    return (2**len(free) - (0 if any(q) else scale*2**len(q)))//2
assert fixed_count(np.eye(24,dtype=np.uint8)) == 8386560
def cyc(p):
    seen=set()
    z=[]
    for i in range(len(p)):
        if i not in seen:
            j=i; n=0
            while j not in seen:
                seen.add(j); j=int(p[j]); n+=1
            z.append(n)
    return tuple(sorted(Counter(z).items()))
# Keep reproducible words for distinct observed (cycle type, fixed count) pairs.
rng=random.Random(310276)
reps={}
for rep in range(1800):
    w=''.join(str(rng.randrange(3)) for _ in range(rng.randrange(18,70)))
    p=np.arange(276); m=np.eye(24,dtype=np.uint8)
    for k in map(int,w):
        p=pg[k][p]; m=(mg[k]@m)&1
    c=cyc(p); F=fixed_count(m)
    assert F > 0
    key=(c,F)
    if key not in reps or len(w)<len(reps[key]): reps[key]=w
print("distinct stabilizer signatures",len(reps))
for (c,F),w in sorted(reps.items(),key=lambda x:(lcm(*(i for i,n in x[0][0])),x[0])):
    print(lcm(*(i for i,n in c)), F, ' '.join(f'{i}^{n}' for i,n in c),w)
```
