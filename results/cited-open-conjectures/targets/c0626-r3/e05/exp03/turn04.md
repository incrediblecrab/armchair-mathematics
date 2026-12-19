```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from math import comb, factorial
import numpy as np

# Extend the 13-cell test to arbitrary capacities, including two marked cells.
# At most 14 occupied cells and length 89 imply at least 21 whole triples.
# Trim to 21 triples. Their positive capacities are 1 or 2, on m=11..14
# cells, exactly 21-m of them doubled. The m=13 case was run in turn 1.
pairs = [(a,b) for a in range(16) for b in range(a,16)]
maps = [[sum(((a>>i)&1)<<p[i] for i in range(4)) for a in range(16)]
        for p in permutations(range(4)) if (p[0]^p[1])==1 and (p[2]^p[3])==1]
A = np.zeros((6,24),dtype=np.int16)
for h in range(24):
    j,i = divmod(h,4)
    A[0,h] = 1
    A[1+i//2,h] = 1-2*(i%2)
    A[3+j//2,h] = 1-2*(j%2)

def ker(C):
    B = A[:,C].copy() % 3
    piv = []
    for j in range(len(C)):
        d = len(piv)
        nz = np.flatnonzero(B[d:,j])
        if not len(nz):
            continue
        v = d+int(nz[0])
        B[[d,v]] = B[[v,d]]
        B[d] = B[d]*B[d,j] % 3
        f = B[:,j].copy()
        f[d] = 0
        B = (B - f[:,None]*B[d]) % 3
        piv.append(j)
    free = sorted(set(range(len(C)))-set(piv))
    K = np.zeros((len(free),len(C)),dtype=np.int16)
    K[:,free] = np.eye(len(free),dtype=np.int16)
    K[:,piv] = -B[:len(piv),free].T % 3
    return K

ms = (11,12,14)
double = {m:np.array([v for v in range(1<<m) if v.bit_count()==21-m],
                     dtype=np.int32) for m in ms}
D = {}
stats = {m:Counter() for m in ms}
examples = {}
for t in combinations_with_replacement(pairs,3):
    cols = sum(t,())
    m = sum(c.bit_count() for c in cols)
    if m not in stats:
        continue
    orbit = {tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in t)) for f in maps}
    if t!=min(orbit):
        continue
    w = len(orbit)*6*2**sum(a!=b for a,b in t)
    for n in Counter(t).values():
        w //= factorial(n)
    C = [4*j+i for j,c in enumerate(cols) for i in range(4) if (c>>i)&1]
    K = ker(C)
    d = len(K)
    if d not in D:
        D[d] = ((np.arange(3**d)[:,None]//(3**np.arange(d)))%3).astype(np.int16)
    Z = (D[d] @ K) % 3
    Z = Z[Z.sum(axis=1)==15]
    good = np.zeros(1<<m,dtype=bool)
    good[(Z==2).astype(np.int32) @ (1<<np.arange(m,dtype=np.int32))] = True
    for i in range(m):
        V = good.reshape(-1,2,1<<i)
        V[:,1,:] |= V[:,0,:]
    left = double[m][~good[double[m]]]
    s = stats[m]
    s["support_orbits"] += 1
    s["labelled_21_triple_profiles"] += w*len(double[m])
    s["no_15_sum_labelled"] += w*len(left)
    s["no_15_sum_unweighted"] += len(left)
    if len(left) and m not in examples:
        pat = int(left[0])
        examples[m] = [(h,1+((pat>>i)&1)) for i,h in enumerate(C)]
for m,s in stats.items():
    assert s["labelled_21_triple_profiles"] == comb(24,m)*comb(m,21-m)
    print("positive triple cells",m,dict(s))
print("first misses (cell 4*column+row, triple capacity):",examples)
```
