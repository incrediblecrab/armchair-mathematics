```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from math import comb, prod
import numpy as np

def bits(x):
    return tuple((x >> j) & 1 for j in (2,1,0))

cube = np.array([bits(x) for x in range(8)], dtype=np.int16)
# Put the cap-seven vertex first in each ordered slice.
D = [(a,) + tuple(x for x in U if x != a)
     for U in combinations(range(8),6) for a in U]
Di = {u:i for i,u in enumerate(D)}
maps = []
for pi in permutations(range(3)):
    for flip in range(8):
        f = [sum(bits(x)[pi[j]] << (2-j) for j in range(3)) ^ flip for x in range(8)]
        maps.append([Di[(f[u[0]],)+tuple(sorted(f[x] for x in u[1:]))] for u in D])

# Adversarial positive splits: minor cap 2 at every vertex, major cap 5 or 6.
# All tripled copies must use major heights. Reduced caps are (1,2,2,2,2,2)
# on both sides, forcing the split 9+9 modulo 3.
p = []
for i,j in combinations_with_replacement(range(6),2):
    a = [1,2,2,2,2,2]
    a[i] -= 1
    a[j] -= 1
    if min(a) >= 0:
        p.append(a)
P = np.array(p, dtype=np.int16)
assert len(P) == 20
res = [P @ cube[list(u)] % 3 for u in D]
H = np.array(list(product(range(3), repeat=7)), dtype=np.int16).T

def free_rows(A):
    B = A.T.copy() % 3
    r = 0
    piv = []
    for c in range(B.shape[1]):
        k = next((k for k in range(r,len(B)) if B[k,c]), None)
        if k is None:
            continue
        B[[r,k]] = B[[k,r]]
        B[r] = B[r]*int(B[r,c]) % 3
        for k in range(r+1,len(B)):
            B[k] = (B[k]-B[k,c]*B[r]) % 3
        piv.append(c)
        r += 1
    assert r == 5
    return [c for c in range(12) if c not in piv]

def geometry(u,w):
    return np.column_stack((np.repeat([0,1],6),cube[list(u+w)])).astype(np.int16)

seen, hist = set(), Counter()
example = None
orbits = 0
for i,u in enumerate(D):
    for j,w in enumerate(D):
        if (i,j) in seen:
            continue
        orbit = {(f[i],f[j]) for f in maps}
        seen.update(orbit)
        orbits += 1
        V = geometry(u,w)
        J = free_rows(np.column_stack((np.ones(12,dtype=np.int16),V)))
        a,b = np.nonzero(np.all((res[i][:,None,:]+res[j][None,:,:])%3 == 0,axis=2))
        Q = np.column_stack((P[a],P[b]))
        hits = np.sum(Q[:,J] @ H % 3 == 0,axis=0)
        for h,n in zip(*np.unique(hits,return_counts=True)):
            hist[int(h)] += len(orbit)*int(n)
        if example is None and np.any(hits == 0):
            h = np.zeros(12,dtype=np.int16)
            h[J] = H[:,np.flatnonzero(hits == 0)[0]]
            example = (u,w,h)
assert len(seen) == 168**2 and sum(hist.values()) == 168**2*3**7
print("major-only tripling, minor cap 2 everywhere: geometry orbits, labeled geometries,"
      " normalized cases, failures, min/max #profiles:",
      orbits,len(seen),sum(hist.values()),hist[0],min(hist),max(hist))
if example is None:
    example = (D[0],D[-1],np.zeros(12,dtype=np.int16))
u,w,h = example
V = geometry(u,w)
major = np.array([5,6,6,6,6,6]*2)
minor = np.full(12,2)
h1 = (h + np.repeat([1,3],6)) % 9
print("exact-count case: ordered low-three-bit vertices by slice:",u,w,
      "major heights:",h.tolist(),"minor heights:",h1.tolist())

def slice_F(b):
    F = np.zeros((48,9,9,9,9),dtype=np.int64)
    F[(0,)*5] = 1
    t = 0
    for i in range(6*b,6*b+6):
        for cap,height in ((major[i],h[i]),(minor[i],h1[i])):
            g = tuple(map(int,V[i,1:]))+(int(height),)
            for _ in range(cap):
                F[1:t+2] += np.roll(F[:t+1],g,axis=(1,2,3,4))
                t += 1
    assert t == 47 and all(int(F[j].sum()) == comb(47,j) for j in range(48))
    return F

F0,F1 = slice_F(0),slice_F(1)
neg = np.ix_(*([(-np.arange(9))%9]*4))
counts = [sum(int(a)*int(b) for a,b in zip(F0[54-n].flat,F1[n][neg].flat))
          for n in (9,18,27,36,45)]
print("exact N54 contributions at n=9,18,27,36,45:",counts,"total:",sum(counts))

for C in combinations(range(12),6):
    x = np.full(12,3,dtype=np.int16)
    x[list(C)] = 6
    if np.any(x @ V % 9):
        continue
    paths = {int(x @ h)%9:()}
    for i in range(12):
        paths = {(s+int(h1[i]-h[i])*a)%9:path+(a,) for s,path in paths.items()
                 for a in range(max(0,int(x[i]-major[i])),min(int(x[i]),2)+1)}
    if 0 in paths:
        z = np.array(paths[0])
        total = (x @ V).tolist()+[int((x-z) @ h + z @ h1)]
        index_count = prod(comb(int(M),int(a))*comb(2,int(b))
                           for M,a,b in zip(major,x-z,z))
        assert not any(t%9 for t in total) and sum(x)==54 and index_count<=sum(counts)
        print("explicit major/minor selections:",(x-z).tolist(),z.tolist(),
              "ordinary sum:",total,"indexed choices for profile:",index_count)
        break
else:
    raise AssertionError("no interior witness")
```
