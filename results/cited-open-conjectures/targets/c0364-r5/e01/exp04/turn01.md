```python
from itertools import permutations
from math import comb
from collections import Counter
import numpy as np

D = 10
blocks = [(a, b, 0) for a in range(1, D + 1) for b in range(a + 1)]
P = list(permutations(range(3)))
sign = np.array([(-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)) for p in P], dtype=np.int64)
signs = (sign[:, None, None] * sign[None, :, None] * sign[None, None, :]).ravel()
rho = (2, 1, 0)

def dim(t):
    a, b, c = t
    return (a-b+1)*(b-c+1)*(a-c+2)//2

# Zero padding implements K(u,v)=0 whenever either argument is negative.
umin, umax = -36*D-6, 18*D
vmin, vmax = -18*D-6, 12*D
stride = vmax-vmin+1
origin = -umin*stride-vmin
table = np.zeros((umax-umin+1, stride), dtype=np.int64)
for u in range(umax+1):
    for v in range(vmax+1):
        m = min(u, v)
        table[u-umin, v-vmin] = (abs(u-v)+1)*comb(m+3, 3)+2*comb(m+3, 4)
table = table.ravel()

def encode(t, M):
    return np.array([(M*t[p[0]] + rho[p[0]] - 2)*stride - M*t[p[2]] - rho[p[2]]
                     for p in P], dtype=np.int64)

terms = {M: [encode(t, M) for t in blocks] for M in range(1, 7)}
def numer(i, j, k, M):
    L = terms[M]
    return (L[i][:, None, None] + L[j][None, :, None] + L[k][None, None, :]).ravel()

targets, offsets, dims = {}, {}, {}
for n in range(1, 6*D+1):
    ts = [(n-y-z, y, z) for z in range(n//3+1) for y in range(z, (n-z)//2+1)]
    targets[n] = ts
    offsets[n] = np.array([-x*stride+z for x,y,z in ts], dtype=np.int64)[:, None]
    dims[n] = np.array(list(map(dim, ts)), dtype=np.int64)

def coeff(i, j, k, M, off):
    return table[origin + M*off + numer(i, j, k, M)] @ signs

def ordinary(i, j, k, mu):
    (a,b,_), (c,d,_), (e,f,_) = (blocks[x] for x in (i,j,k))
    lam = (c+e,c+e,e,e,0,0)
    nu = tuple(x+y for x,y in zip(lam,(a,b,c,d,e,f)))
    return lam, mu, nu

# A control away from c(1)=3: does this implementation detect degree four?
h = blocks.index((2,1,0))
off = np.array([[-4*stride+2]], dtype=np.int64)
quartic = [1] + [int(coeff(h,h,h,M,off)[0]) for M in range(1,7)]
print("control", ordinary(h,h,h,(4,3,2)), quartic,
      "fourth differences", np.diff(quartic, n=4).tolist(), flush=True)

counts, examples = Counter(), {}
trials = triples = 0
for k, C in enumerate(blocks):
    for j in range(k+1):
        B = blocks[j]
        for i in range(j+1):
            A = blocks[i]
            n = sum(A)+sum(B)+sum(C)
            off = offsets[n]
            vals = coeff(i,j,k,1,off)
            assert vals.min() >= 0 and int(vals @ dims[n]) == dim(A)*dim(B)*dim(C), (A,B,C)
            trials += len(vals)
            triples += 1
            hits = np.flatnonzero(vals == 3)
            if not len(hits):
                continue
            stretched = np.stack([coeff(i,j,k,M,off[hits]) for M in range(2,7)], axis=1)
            lin = (stretched == [5,7,9,11,13]).all(axis=1)
            tri = (stretched == [6,10,15,21,28]).all(axis=1)
            kind = ("cube","repeated pair","distinct")[len({i,j,k})-1]
            for label, mask in (("linear",lin), ("triangular",tri), ("other",~(lin|tri))):
                num = int(mask.sum())
                if not num:
                    continue
                key = (kind,label)
                counts[key] += num
                if key not in examples:
                    r = int(np.flatnonzero(mask)[0])
                    mu = targets[n][hits[r]]
                    examples[key] = (A,B,C,ordinary(i,j,k,mu),[3]+stretched[r].tolist())
                    print("first",key,examples[key],flush=True)
    if C[0] == C[1] and C[0] in (4,7,10):
        print("width <=", C[0], "block triples",triples,"targets tested",trials,
              "base-three",sum(counts.values()),"counts",sorted(counts.items()),flush=True)
```
