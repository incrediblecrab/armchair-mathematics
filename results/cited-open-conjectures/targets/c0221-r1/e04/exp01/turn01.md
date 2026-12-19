```python
import numpy as np
from random import Random
from functools import lru_cache

p, m, n, s = 65537, 65538, 6, 7

@lru_cache(None)
def comps(d, length):
    if length == 1:
        return [(d,)]
    return [(i,) + tail for i in range(d + 1)
            for tail in comps(d - i, length - 1)]

source = comps(s, n)
index = {a: i for i, a in enumerate(source)}

def stack(r, q, orders):
    rows = [(k, b) for k in orders for b in comps(s-k, n)]
    A = np.zeros((len(rows), len(source)), dtype=np.int64)
    for i, (k, b) in enumerate(rows):
        for j in range(n):
            a = list(b)
            a[j] += k
            A[i, index[tuple(a)]] = (1 + q*(r[j] + m*b[j])) % p
    return A

def eliminate(A, limit=None):
    B = A.copy()
    perm = np.arange(len(B))
    cols = []
    det = 1
    for j in range(B.shape[1]):
        h = len(cols)
        nz = np.flatnonzero(B[h:, j])
        if not len(nz):
            continue
        i = h + int(nz[0])
        if i != h:
            B[[h,i]] = B[[i,h]]
            perm[[h,i]] = perm[[i,h]]
        pivot = int(B[h,j])
        det = det * pivot % p
        below = h + 1 + np.flatnonzero(B[h+1:,j])
        if len(below):
            factors = (B[below,j] * pow(pivot,-1,p)) % p
            B[below,j:] = (B[below,j:] - factors[:,None]*B[h,j:]) % p
        cols.append(j)
        if len(cols) == limit or len(cols) == len(B):
            break
    rows = perm[:len(cols)].tolist()
    inversions = sum(sum(a > b for b in rows[i+1:]) for i,a in enumerate(rows))
    return sorted(rows), cols, (-det if inversions % 2 else det) % p

r0 = (0,17,283,4099,17921,49157)
hilb = [1]
for i in range(1,n+1):
    hilb = np.convolve(hilb, [1]*i).tolist()
classrank = len(source) - hilb[s]
print("source, classical nullity, classical rank:", len(source), hilb[s], classrank)
for orders in (range(1,3), range(1,7), range(1,8)):
    A = stack(r0,0,orders)
    R,C,d = eliminate(A)
    print("q=0, orders",list(orders),"shape",A.shape,"rank mod p",len(C),"pivot minor",d)

rng = Random(65538)
tuples = [r0, (0,1,2,3,4,5), (0,0,0,0,0,0)]
tuples += [tuple(rng.sample(range(m),n)) for _ in range(8)]
saved = False
for r in tuples:
    A = stack(r,1,(1,2))
    R,C,d = eliminate(A)
    print("q=1",r,"degree",sum(r)+s*m,"shape",A.shape,"rank",len(C),"nullity",len(source)-len(C),"pivot minor",d,flush=True)
    if len(C) > classrank and not saved:
        R,C,d = eliminate(A,classrank+1)
        RR,CC,check = eliminate(A[np.ix_(R,C)])
        assert len(CC) == classrank+1 and check == d != 0
        print("CERTIFICATE: q=1; prime",p,"r",r,"size",len(C),"det",d,
              "omit rows",sorted(set(range(A.shape[0]))-set(R)),
              "omit columns",sorted(set(range(A.shape[1]))-set(C)),flush=True)
        saved = True
```
