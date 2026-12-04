```python
from itertools import product
from math import comb
import numpy as np

def inverse3(M):
    b = len(M)
    A = np.column_stack((M, np.eye(b, dtype=np.int64))) % 3
    for j in range(b):
        nz = np.flatnonzero(A[j:,j])
        if not len(nz):
            return None
        i = j + int(nz[0])
        A[[i,j]] = A[[j,i]]
        A[j] = A[j]*A[j,j] % 3
        v = A[:,j].copy()
        v[j] = 0
        A = (A-v[:,None]*A[j]) % 3
    return A[:,b:]

def block_certificate(M, V, h):
    b = len(M)
    r = b*h
    assert h >= 2 and r % 3 == 2
    # Reserve 2 or 4 blocks; the rest come in triples of exact length 6b.
    e = 2 if h%3 == 2 else 4
    a = V.sum(axis=1) % 3                 # M a = 1
    triple = np.stack([(-a+j)%3 for j in range(3)])
    assert int(triple.sum()+((-triple@M.T)%3).sum()) == 6*b
    # In each reserved pair enforce y+y'=a modulo 3, hence x+x'=2
    # as integers in every coordinate. Only the integer y-pair sums vary.
    A = np.tile(a,(e//2,1))
    base = 2*A.size + int(A.sum())
    target = 2*e*b+2
    avail = np.flatnonzero(A.ravel()!=2)
    assert base <= target <= base+3*len(avail) and (target-base)%3 == 0
    pair_sums = A.copy()
    pair_sums.ravel()[avail[:(target-base)//3]] += 3
    y0 = np.minimum(pair_sums,2)
    Y = np.concatenate([y0,pair_sums-y0]+[triple]*((h-e)//3))
    X = (-Y@M.T)%3
    assert Y.shape==(h,b) and np.all((0<=Y)&(Y<=2))
    assert np.all((X+Y@M.T)%3==0) and int(X.sum()+Y.sum()) == 2*r+2
    return int(np.count_nonzero(X==1)+np.count_nonzero(Y==1))

rng = np.random.default_rng(413)
checks = 0
for b in (1,2,4,5,7,8,10,11,16,17,31,32):
    seeds = []
    if b<=2:
        cols = [c for c in product(range(3),repeat=b) if sum(c)%3==1]
        for C in product(cols,repeat=b):
            M = np.array(C).T
            V = inverse3(M)
            if V is not None:
                seeds.append((M,V))
    else:
        while len(seeds)<80:
            M = rng.integers(0,3,size=(b,b))
            M[-1] = (1-M[:-1].sum(axis=0))%3
            V = inverse3(M)
            if V is not None:
                seeds.append((M,V))
    hs = [h for h in range(2,18) if b*h%3==2 and b*h>=5]
    for M,V in seeds:
        for h in hs:
            block_certificate(M,V,h)
            checks += 1
    print("block dimension, invertible seeds, tested h:", b,len(seeds),hs)
print("explicit block witnesses verified:",checks)

# In an even circulant r=2m, the half-turn commutes with M, and M1=1.
# Force y_i+y_{i+m}=1 mod 3: the x-pair sums are exactly 2. Use d
# pairs (2,2); the other m-d pairs can be (1,0) or (0,1).
for r in (8,14,20,26,32,50,98):
    m = r//2
    d = (m+2)//3
    assert 3*m+3*d==2*r+2
    y = np.r_[np.full(d,2),np.ones(m-d,dtype=int),
              np.full(d,2),np.zeros(m-d,dtype=int)]
    ii = np.arange(r)
    for _ in range(80):
        c = rng.integers(0,3,size=r)
        c[-1] = (1-c[:-1].sum())%3
        M = c[(ii[:,None]-ii)%r]
        x = (-M@y)%3
        assert np.all(x[:m]+x[m:]==2) and (x+y).sum()==2*r+2
    print("even full cyclic rank, universal indexed lower bound:",r,comb(m,d)*4**(m-d))
```
