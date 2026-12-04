```python
from functools import lru_cache
from itertools import combinations, product
import numpy as np

# Coordinates throughout the count are (u,v,z,k), k=w-v/2.
def points(I, b, p, q, J, n, axial):
    seeds = [(1, 0, 0, i) for i in I] + [(0, 0, 2*n, b), (p, 1, q, J)]
    if axial:
        seeds.append((0, 0, 0, 1))
    V = set()
    for u, v, r, z in seeds:  # r=2w
        for a, c in product((1, -1), repeat=2):
            U, Vv, R, Z = c*u, a*c*v, a*r, c*z
            assert (R-Vv) % 2 == 0
            V.add((U, Vv, Z, (R-Vv)//2))
    return np.array(sorted(V), dtype=np.int64)

@lru_cache(None)
def quads(k):
    return np.array(list(combinations(range(k), 4)), dtype=np.int64)

def facets(P):
    S = P[quads(len(P))]
    A, B, C = (S[:,i] - S[:,0] for i in (1,2,3))
    def minor(i,j,k):
        return (A[:,i]*(B[:,j]*C[:,k]-B[:,k]*C[:,j])
                - A[:,j]*(B[:,i]*C[:,k]-B[:,k]*C[:,i])
                + A[:,k]*(B[:,i]*C[:,j]-B[:,j]*C[:,i]))
    N = np.column_stack((minor(1,2,3), -minor(0,2,3),
                         minor(0,1,3), -minor(0,1,2)))
    d = (N*S[:,0]).sum(axis=1)
    # The origin is the group average, interior for every full-dimensional P.
    if not np.any(d):
        return None
    N = N[d != 0] * np.sign(d[d != 0])[:,None]
    d = np.abs(d[d != 0])
    keep = (N @ P.T <= d[:,None]).all(axis=1)
    F = np.column_stack((N[keep], d[keep]))
    return np.unique(F // np.gcd.reduce(np.abs(F), axis=1)[:,None], axis=0)

@lru_cache(None)
def grid(bounds):
    return np.array(list(product(*(range(l,h+1) for l,h in bounds))), dtype=np.int64)

def fixed_counts(P, F, m):
    low, high = m*P.min(axis=0), m*P.max(axis=0)
    B = grid(tuple(zip(low[:3], high[:3])))
    u,v,z = B.T
    slack = m*F[:,4,None] - F[:,:3] @ B.T
    c = F[:,3]
    lo = np.full(len(B), low[3])
    hi = np.full(len(B), high[3])
    pos, neg = c > 0, c < 0
    if np.any(pos):
        hi = np.minimum(hi, (slack[pos] // c[pos,None]).min(axis=0))
    if np.any(neg):
        lo = np.maximum(lo, (-(slack[neg] // (-c[neg,None]))).max(axis=0))
    valid = (slack[c == 0] >= 0).all(axis=0) & (lo <= hi)
    length = np.where(valid, hi-lo+1, 0)
    return (length.sum(),
            np.count_nonzero(valid & (v == 0) & (lo <= 0) & (0 <= hi)),
            length[(u == 0) & (v == 0) & (z == 0)].sum(),
            np.count_nonzero(valid & (u == 0) & (z == 0) & (v % 2 == 0)
                             & (2*lo <= -v) & (-v <= 2*hi)))

den = np.array([[1,1,1,1], [-5,-1,1,1], [10,-2,-2,-2],
                [-10,2,-2,-2], [5,1,1,1]])
chars = np.array([[1,a,b,a*b] for a,b in product((1,-1), repeat=2)])

@lru_cache(None)
def test(I,b,p,q,J,n,axial):
    P = points(I,b,p,q,J,n,axial)
    F = facets(P)
    if F is None:
        return None
    N = np.array([(1,1,1,1)] + [fixed_counts(P,F,m) for m in range(1,5)])
    assert N[:,2].tolist() == [2*n*m+1 for m in range(5)]
    assert N[:,3].tolist() == [2*(m//2)+1 for m in range(5)]
    T = np.array([(den[:i+1]*N[i::-1]).sum(axis=0) for i in range(5)])
    mult4 = T @ chars.T
    assert not np.any(mult4 % 4)
    return N,T,mult4//4

def sweep(label, keys):
    rows, skipped = [], 0
    for key in dict.fromkeys(keys):
        out = test(*key)
        if out is None:
            skipped += 1
        else:
            rows.append((key,out))
    M = np.array([out[2] for _,out in rows])
    print(label, "full-dimensional / lower-dimensional:",len(rows),skipped)
    print("character order (++,+-,-+,--); degree 2,3 minima:",M[:,2:4].min(axis=0).tolist())
    print("degree 2,3 maxima:",M[:,2:4].max(axis=0).tolist(),
          "zero counts:",(M[:,2:4]==0).sum(axis=0).tolist())
    bad = [i for i in range(len(rows)) if M[i].min()<0]
    print("negative instances:",len(bad))
    for i in dict.fromkeys(bad[:3]+[int(M[:,j].min(axis=1).argmin()) for j in (2,3)]):
        key,(N,T,L) = rows[i]
        print("key (I,b,p,2s,J,n,axial):",key,
              "fixed counts:",N.tolist(),"phi[2:4]:",T[2:4].tolist(),
              "multiplicities:",L[2:4].tolist())
    return rows

start = sweep("prescribed start", (
    ((0,1),b,0,1,J,n,False) for n in (1,2,3,4,8,16,32)
    for b,J in product(range(4), repeat=2)))
for n in (1,2,3,4,8,16,32):
    L = np.array([out[2][2:4] for key,out in start if key[5]==n])
    print("start n =",n,"least over all heights and characters by degree:",L.min(axis=(0,2)).tolist())

sweep("tip-height and edge variants", (
    (I,b,p,q,J,n,axial)
    for n in (1,2,3,5) for q in range(1,2*n,2)
    for I in ((0,), (0,1), (-1,1), (0,3))
    for p in (0,1) for b in (0,1,2) for J in (-2,-1,0,1,2,3)
    for axial in ((False,True) if b==0 else (False,))))
```
