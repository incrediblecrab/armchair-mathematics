```python
from itertools import permutations, product, combinations
from collections import Counter
from math import comb
import numpy as np

# Reduce the unbounded search to generator supports. Four SL3 flags have
# weights (p_i,q_i); the fourth is dual to the target. The SL3 invariant
# generators are the 12 off-diagonal contractions and the 8 determinants.
# Store the eight weight coordinates in base 8: each coordinate occurs
# in only six generators, so summing a support incurs no carries.
gens = []
for i in range(4):
    for j in range(4):
        if i != j:
            gens.append(8**(2*i) + 8**(2*j+1))
for I in combinations(range(4),3):
    for side in (0,1):
        gens.append(sum(8**(2*i+side) for i in I))
degrees = np.array([0], dtype=np.int64)
for g in gens:
    degrees = np.concatenate((degrees,degrees+g))
assert len(degrees) == 2**20
degrees = np.unique(degrees)
p = np.stack([(degrees//8**(2*i))%8 for i in range(4)], axis=1)
q = np.stack([(degrees//8**(2*i+1))%8 for i in range(4)], axis=1)
nf = ((p>0)&(q>0)).sum(axis=1)
print("distinct support degrees by number of full flags",
      sorted(Counter(nf.tolist()).items()),flush=True)
# With at most two full flags, the two non-full ones can both be Pieri
# factors. Investigate all remaining supports, modulo S4 and global duality.
p,q = p[nf>=3],q[nf>=3]
direct = np.sort(8*p+q,axis=1)
dual = np.sort(8*q+p,axis=1)
radix = np.array([64**3,64**2,64,1], dtype=np.int64)
keys = np.unique(np.minimum(direct@radix,dual@radix))
print("canonical support degrees to test",len(keys),flush=True)

P = list(permutations(range(3)))
par = [(-1)**sum(v[i]>v[j] for i in range(3) for j in range(i+1,3)) for v in P]
I = np.array(list(product(range(6),repeat=3)))
first = np.array([v[0] for v in P])[I]
last = np.array([v[2] for v in P])[I]
signs = np.prod(np.array(par)[I],axis=1)
rho = np.array([2,1,0])
du = rho[first].sum(axis=1)-6
dv = -rho[last].sum(axis=1)
K = np.zeros((224,224),dtype=np.int64)
for u in range(len(K)-1):
    for v in range(len(K)-1):
        a = min(u,v)
        K[u+1,v+1] = (abs(u-v)+1)*comb(a+3,3)+2*comb(a+3,4)

def rays(key):
    flags = [divmod((int(key)//int(r))%64,8) for r in radix]
    blocks = np.array([(a+b,b,0) for a,b in flags[:3]])
    a,b = flags[3]
    det,rem = divmod(int(blocks.sum())-(2*a+b),3)
    assert rem == 0 and det >= 0
    mu = (a+b+det,a+det,det)
    U = blocks[np.arange(3),first].sum(axis=1)-mu[0]
    V = mu[2]-blocks[np.arange(3),last].sum(axis=1)
    return flags,U,V

def value(U,V,M):
    u,v = M*U+du,M*V+dv
    return int(K[np.maximum(0,u+1),np.maximum(0,v+1)] @ signs)

counts = Counter()
exceptions = []
for key in keys:
    flags,U,V = rays(key)
    h = value(U,V,1)
    assert h>=1
    full = sum(a>0 and b>0 for a,b in flags)
    counts[full,min(h,4)] += 1
    if h <= 3:
        seq = [value(U,V,M) for M in range(1,7)]
        if seq != [1+(h-1)*M for M in range(1,7)]:
            exceptions.append((flags,seq))
print("orbits by (full flags, min(c(1),4))",sorted(counts.items()))
print("nonlinear low-dimensional-weight-space sequences",len(exceptions),exceptions[:10])
```
