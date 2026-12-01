```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
import numpy as np

def gamma_weights(q):
    W = np.zeros((1 << q, 3), dtype=np.int64)
    for s in range(16):
        if s & (s >> 1):
            continue
        v = ((1 << q) - 1) ^ s
        u = v
        while True:
            W[u, s.bit_count()] += (-1)**((u ^ v).bit_count())
            if not u:
                break
            u = (u-1) & v
    return W

W4, W5 = gamma_weights(4), gamma_weights(5)

# Three nonisomorphic tied maximizers, chosen for different nonpaving dependencies.
# Each specification gives the rank-three dual by its simplified exceptional
# lines and the class of each labeled point. A four-point Boolean coatom K
# gives the winning contribution, which is also checked in every extension.
fano = sorted({(1 << (i-1)) | (1 << (j-1)) | (1 << ((i^j)-1))
               for i,j in combinations(range(1,8),2)})
specs = [
    ("two intersecting lines", [31,225], list(range(8))),
    ("Fano with parallel copy", fano, list(range(7))+[0]),
    ("four doubled classes", [], [0,0,1,1,2,2,3,3]),
]

def seed(lines, cls):
    def dual(s):
        v = 0
        for i,k in enumerate(cls):
            if s & (1 << i):
                v |= 1 << k
        if v.bit_count() < 3:
            return v.bit_count()
        return 2 if any((v & L) == v for L in lines) else 3
    r = np.array([s.bit_count()-3+dual(255^s) for s in range(256)],dtype=np.int64)
    assert r[-1] == 5 and all(r[1<<i | 1<<j] == 2 for i,j in combinations(range(8),2))
    K = next(s for s in range(256) if s.bit_count()==4 and r[s]==4
             and all(r[s | (1<<i)] == 5 for i in range(8) if not (s>>i)&1))
    return r,K

def add_on_line(r,h):
    s = np.arange(len(r))
    return np.concatenate((r, np.minimum(r+1, r[s | 256 | (1<<h)])))

def compute(r,K):
    n = len(r).bit_length()-1
    flat = np.ones(len(r),dtype=bool)
    for i in range(n):
        b = 1<<i
        v = r.reshape(-1,2*b)
        flat.reshape(-1,2*b)[:,:b] &= v[:,:b] < v[:,b:]
    flat[-1] = False
    fs = np.flatnonzero(flat)
    rr = r[fs]
    F = np.zeros((len(fs),32),dtype=np.int64)
    F[0,0] = 1
    for j in range(1,6):
        lo,hi = np.flatnonzero(rr<j),np.flatnonzero(rr==j)
        inc = ((fs[hi,None] & fs[lo]) == fs[lo]).astype(np.int64)
        b = 1<<(j-1)
        F[hi,b:2*b] = inc @ F[lo,:b]
    full = tuple(map(int,F.sum(axis=0) @ W5))
    order = ([i for i in range(8) if (K>>i)&1] + [8]
             + [i for i in range(8) if not (K>>i)&1] + list(range(9,n)))
    H = fs[rr==5]
    prefix = []
    for h in H:
        z = 0
        for i in order:
            if not (int(h)>>i)&1:
                break
            z |= 1<<i
        prefix.append(z)
    X = fs[rr<5]
    filt = ((H[:,None] & X)==X) & (r[np.array(prefix)[:,None] | X]<5)
    parts = filt.astype(np.int64) @ (F[rr<5,:16] @ W4)
    assert np.min(parts)>=0 and tuple(parts.sum(axis=0))==full
    assert tuple(parts[np.flatnonzero(H==255)[0]])==(0,1,8)
    return full, Counter(tuple(map(int,row)) for row in parts if row.any())

def discr(g):
    a,b,c = g
    return b*b-4*a*c

def signed(g,i,d):
    a,b,c = g
    return d*d*a-i*d*b+i*i*c

combined = Counter()
for name,lines,cls in specs:
    r,K = seed(lines,cls)
    base = np.concatenate((r,r+1))
    pol, loc = {}, Counter()
    keys = [()] + [((h,i),) for h in range(8) for i in (1,2)]
    keys += [((h,i),(k,j)) for h,k in combinations(range(8),2)
             for i in (1,2) for j in (1,2)]
    minimum, closest = None,None
    for key in keys:
        v = base
        for h,i in key:
            for _ in range(i):
                v = add_on_line(v,h)
        g,parts = compute(v,K)
        pol[key] = g
        loc.update(parts)
        assert min(g)>0
        delta = discr(g)
        row = (delta,key,g)
        minimum = min(minimum,row) if minimum is not None else row
        row = (Fraction(delta,g[1]**2),key,g,delta)
        closest = min(closest,row) if closest is not None else row
        if delta < 0:
            print("COUNTEREXAMPLE",name,lines,cls,K,key,g,delta,flush=True)
    # Check separate affinity in the two multiplicities, and store its four
    # coefficient triples (the constant, two increments, and mixed increment).
    directions = set()
    for h,k in combinations(range(8),2):
        def at(i,j):
            return np.array(pol[tuple(z for z in [(h,i),(k,j)] if z[1])])
        z = at(0,0)
        x,y = at(1,0)-z,at(0,1)-z
        xy = at(1,1)-z-x-y
        for i in range(3):
            for j in range(3):
                assert np.array_equal(at(i,j),z+i*x+j*y+i*j*xy)
        directions.update(tuple(map(int,a)) for a in [z,x,y,xy])
    combined.update(loc)
    print(name,"K mask",K,"extension parameters",len(pol),
          "distinct full G",len(set(pol.values())),"base",pol[()],
          "minimum Delta",minimum,"minimum Delta/B^2",closest,flush=True)
    print("  full Delta range",min(map(discr,pol.values())),max(map(discr,pol.values())),
          "36G(-1/6) range",min(signed(g,1,6) for g in pol.values()),
          max(signed(g,1,6) for g in pol.values()),
          "local distinct",len(loc),"max 100S(-1/10)",max(signed(g,1,10) for g in loc))
    print("  multi-affine coefficient triples: count",len(directions),
          "component minima",tuple(min(g[i] for g in directions) for i in range(3)),
          "max 100Q(-1/10)",max(signed(g,1,10) for g in directions),flush=True)

print("distinct nonzero hyperplane contributions across extensions:",len(combined))
print("strict shared cuts with numerator 1:",
      [-Fraction(1,d) for d in range(1,51) if all(signed(g,1,d)<0 for g in combined)])
for d in (6,8,9,10,11,12,13,14):
    print("d",d,"max d^2 S(-1/d) and extremizer",
          max((signed(g,1,d),g) for g in combined))
```
