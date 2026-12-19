```python
from itertools import product
from functools import lru_cache
from collections import Counter
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

# Diamond boundary H,L,X,R in this order; H is the hub, L,R are ports.
# Glue successive radial edges HR and HL, using a fresh X in each sector.
H,L,X,R = range(4)
faces = {
    "HX": ((H,L,X), (H,X,R)),
    "LR": ((H,L,R), (L,X,R)),
}
# Face type -1: bare. Type t=0,...,7: insert a center, then insert
# a degree-three guard in child face (corner i, corner i+1, center)
# for every set bit i of t. Indices follow the displayed face order.
types = range(-1,8)
col = range(4)
bit = (1,2,4,8)

@lru_cache(None)
def half(t, c):
    cm = tuple(bit[x] for x in c)
    boundary = tuple(cm[(i+1)%3] | cm[(i+2)%3] for i in range(3))
    if t == -1:
        return (boundary,)
    guards = [i for i in range(3) if t & (1<<i)]
    out = set()
    for z in col:
        if any(len({z,c[i],c[(i+1)%3]}) != 3 for i in guards):
            continue
        for g in product(col, repeat=len(guards)):
            if len(set(c+g)) < 3:  # center sees boundary and guards, not itself
                continue
            m = [v | bit[z] for v in boundary]
            for i,y in zip(guards,g):
                m[i] |= bit[y]
                m[(i+1)%3] |= bit[y]
            out.add(tuple(m))
    return tuple(out)

@lru_cache(None)
def placed(f,t,c):
    out = []
    for m in half(t, tuple(c[i] for i in f)):
        a = [0]*4
        for i,b in zip(f,m):
            a[i] = b
        out.append(tuple(a))
    return out

def sector(d,t,u):
    f,g = faces[d]
    needX = 3 if d=="HX" or (X in f and t>=0) or (X in g and u>=0) else 2
    S = set()
    for l,x,r in product(col,repeat=3):
        c = (0,l,x,r)  # unrestricted up to renaming the hub color
        for h1,l1,x1,r1 in placed(f,t,c):
            for h2,l2,x2,r2 in placed(g,u,c):
                if (x1|x2).bit_count() >= needX:
                    S.add((l,l1|l2,r,r1|r2,h1|h2))
    return frozenset(S)

cache = {}
classes = {}
for d,t,u in product(faces,types,types):
    S = sector(d,t,u)
    cache[d,t,u] = S
    classes.setdefault(S,[]).append((d,t,u))
print("patches, distinct exact relations:", len(cache),len(classes))
for d in faces:
    sizes = [len(v) for k,v in cache.items() if k[0]==d]
    print(d,"signature count range",min(sizes),max(sizes),
          "distinct",len({v for k,v in cache.items() if k[0]==d}))
print("attainable (L,R) color-pair counts:",
      sorted(Counter(len({(l,r) for l,a,r,b,h in S}) for S in cache.values()).items()))

# Which joint single-color guarantees work for EVERY patch when L=1,R=2?
guarantees = set(product((1,2,3),repeat=2))
for S in classes:
    guarantees &= {(i,j) for l,a,r,b,h in S if (l,r)==(1,2)
                   for i in (1,2,3) if a & bit[i]
                   for j in (1,2,3) if b & bit[j]}
print("universal joint guarantees (color seen at L, color seen at R):",sorted(guarantees))

# Select a restrictive depth-two patch of each diagonal type; both halves
# must contain a guard. Break ties deterministically.
def choose(d):
    return min((p for p in cache if p[0]==d and min(p[1:])>=1),
               key=lambda p:(len(cache[p]),p))
pa,pb = map(choose,faces)
print("A,B and exact signature counts:",pa,len(cache[pa]),pb,len(cache[pb]))

# States carry a port color and its incoming neighbor mask (always contains
# hub color 0). An edge checks the left seam and exports the right mask.
# Sixteen distinct matrix slices store the EXACT hub masks, never their hull.
def transfer(S):
    M = np.zeros((16,32,32),dtype=np.float32)
    for l,a,r,b,h in S:
        assert a&1 and b&1
        for j in range(8):
            if (a | 1 | (j<<1)).bit_count() >= 3:
                M[h,8*l+j,8*r+(b>>1)] = 1
    return M

def mul(A,B):
    C = np.zeros_like(A)
    ia = np.flatnonzero(A.any(axis=(1,2)))
    ib = np.flatnonzero(B.any(axis=(1,2)))
    for i in ia:
        for j in ib:
            np.maximum(C[i|j], A[i] @ B[j], out=C[i|j])
    # Each dot product sums at most 32 zeros/ones, exactly in float32.
    return np.minimum(C,1,out=C)

def powers(M,cap=14):
    seen = {}
    seq = []
    Q = M
    while True:
        key = Q.astype(np.uint8).tobytes()
        if key in seen:
            return seq,seen[key],len(seq)+1-seen[key]
        if len(seq)==cap:
            return seq,None,None
        seq.append(Q)
        seen[key] = len(seq)
        Q = mul(Q,M)

def closed(Q):
    return tuple(i for i in range(16) if np.diagonal(Q[i]).any())

ap,ai,ad = powers(transfer(cache[pa]))
bp,bi,bd = powers(transfer(cache[pb]))
print("A,B powers (first periodic exponent, period):",(ai,ad),(bi,bd))
stats = Counter()
for r,A in enumerate(ap,1):
    for s,B in enumerate(bp,1):
        wp,wi,wd = powers(mul(A,B))
        stats[(wi,wd,tuple(closed(Q) for Q in wp))] += 1
print("exact (A^r B^s)^k trace profiles: (first periodic k, period, masks by k), multiplicity")
for row,count in stats.items():
    print(row,count)
print("Only words of length >=3 define rings here; bit i denotes color i.")
```
