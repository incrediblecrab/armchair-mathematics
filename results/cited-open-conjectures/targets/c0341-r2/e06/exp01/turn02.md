```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import os, tempfile, numpy as np

# Try to certify all depths at once. A triangle keeps only color triples that
# can survive EVERY metrically possible insertion, with one common center color.
P = [(e,o) for e in (2,4,6) for o in (1,3,5,7) if e+o >= 7]
p = len(P)
def compatible(i,j,k):
    for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
        e,o = P[a]; f,h = P[b]; g,t = P[c]
        if e > min(f+g,h+t) or o > min(f+t,h+g):
            return False
    return True
# 6 and 7 denote saturation in the even and odd channels respectively.
# Saturation preserves triangle inequalities since distinct vertices are at
# distance >=1. Odd closed walks shorter than seven are prohibited by e+o>=7.
def tid(i,j,k): return (i*p+j)*p+k
tri = [(i,j,k) for i,j,k in product(range(p),repeat=3) if compatible(i,j,k)]
valid = set(tri)
C = [2**i+2**j for i,j in combinations(range(5),2)]
@lru_cache(None)
def orb(r):
    return tuple(sorted(sum(1<<j for j,c in enumerate(r) if c>>i&1)
                        for i in range(5)))
def reps(n):
    d = {}
    for r in product(C,repeat=n): d.setdefault(orb(r),r)
    return list(d.values())
R,Q = reps(3),reps(4)
oi = {orb(r):i for i,r in enumerate(R)}
F = list(combinations(range(4),3))
local = [[oi[orb(tuple(q[j] for j in f))] for q in Q] for f in F]
lifts = [[sum(1<<i for i,r in enumerate(row) if r==s)
          for s in range(len(R))] for row in local]
@lru_cache(120000)
def lift(f,mask):
    return sum(z for j,z in enumerate(lifts[f]) if mask>>j&1)
@lru_cache(120000)
def project(f,mask):
    return sum(1<<j for j,z in enumerate(lifts[f]) if mask&z)

def allowed(i,a,b):
    e,o = P[i]; n = (a&b).bit_count()
    return (e!=2 or n!=0) and (o!=1 or n==0) and (o!=3 or n!=2)
T = [0]*p**3
for i,j,k in tri:
    T[tid(i,j,k)] = sum(1<<s for s,(a,b,c) in enumerate(R)
                         if allowed(i,a,b) and allowed(j,a,c) and allowed(k,b,c))
# Edge order of K4: 01,02,03,12,13,23. Each of its four faces must be valid.
four = [(tid(a,b,d),tid(a,c,e),tid(b,c,f),tid(d,e,f))
        for a,b,d in tri for c,e,f in product(range(p),repeat=3)
        if (a,c,e) in valid and (b,c,f) in valid and (d,e,f) in valid]
ids = [tid(*t) for t in tri]
print("pair types",P,"ordered triangles",len(tri),"ordered tetrahedra",len(four),
      "palette orbits",len(R),len(Q),flush=True)
for step in range(100):
    U = T.copy()
    L = [[lift(f,m) for m in T] for f in range(4)]
    for h in four:
        m = L[0][h[0]] & L[1][h[1]] & L[2][h[2]] & L[3][h[3]]
        for f,i in enumerate(h): U[i] &= project(f,m)
    hist = Counter(U[i].bit_count() for i in ids)
    print("round",step+1,"deleted",sum((T[i]^U[i]).bit_count() for i in ids),
          "profile sizes",sorted(hist.items()),flush=True)
    if 0 in hist:
        print("first empty triangle",next(tuple(P[u] for u in t) for t in tri
                                          if not U[tid(*t)]))
        break
    if U==T:
        fd,path = tempfile.mkstemp(prefix="og7-strategy-",suffix=".npz")
        os.close(fd)
        np.savez(path,pairs=P,triples=R,strategy=np.array(T,dtype=np.int64))
        print("nonempty fixed point; tetrahedral induction certificate:",path)
        break
    T = U
else:
    raise RuntimeError("no termination within round limit")
```
