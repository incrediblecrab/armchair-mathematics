```python
from itertools import product, combinations
from collections import Counter
import numpy as np

def digits(b):
    return np.array(list(product(range(3), repeat=b)), dtype=np.int16)

def block_poly(M, Y):
    X = (-Y @ M.T) % 3
    if np.any(np.all(X[1:] == 0, axis=1)):
        return None
    L = (X + Y).sum(axis=1)
    assert np.all(L % 3 == 0)
    W = 1 << ((X == 1).sum(axis=1) + (Y == 1).sum(axis=1))
    P = np.zeros(4 * len(M) // 3 + 1, dtype=np.int64)
    np.add.at(P, L // 3, W)
    return tuple(map(int, P))

def coefficient(P, h, k):
    a = [1] + [0] * k
    for _ in range(h):
        a = [sum(v*a[i-j] for j,v in enumerate(P[:i+1])) for i in range(k+1)]
    return a[k]

for b in (1, 2, 4):
    Y = digits(b)
    columns = Y[Y.sum(axis=1) % 3 == 1]
    hist = Counter()
    rep = {}
    for cols in combinations(range(len(columns)), b):
        M = columns[list(cols)].T
        P = block_poly(M, Y)
        if P is not None:
            hist[P] += 1
            rep.setdefault(P, M.tolist())
    lo, hi = 2*b//3, (2*b+2)//3
    bad = sum(n for P,n in hist.items() if not (P[lo] and P[hi]))
    print("block b, unordered bases, distinct P, missing bracketing degree:", b, sum(hist.values()), len(hist), bad)
    for r in range(5, 51, 3):
        if r % b:
            continue
        vals = {P: coefficient(P,r//b,(2*r+2)//3) for P in hist}
        p = min(vals, key=vals.get)
        if r <= 20 or vals[p] == 0:
            print("  r,min,Nmax,argmin P:", r, vals[p], max(vals.values()), p)
        if not vals[p]:
            print("ZERO: block", rep[p], "h", r//b)

def invertible(A):
    A = A.copy() % 3
    for j in range(len(A)):
        nz = np.flatnonzero(A[j:,j])
        if not len(nz):
            return False
        i = j + int(nz[0])
        A[[i,j]] = A[[j,i]]
        A[j] = A[j] * A[j,j] % 3
        A[j+1:] = (A[j+1:] - A[j+1:,j,None]*A[j]) % 3
    return True

def circulant(c,r):
    return sum(a*np.roll(np.eye(r,dtype=np.int16),j,axis=0) for j,a in enumerate(c))

def traces(c,ranks):
    m = len(c)-1
    states = list(product(range(3),repeat=m))
    ids = {s:i for i,s in enumerate(states)}
    top = max(ranks)
    bits = 4*top+1
    mask = (1 << bits)-1
    incoming = [[] for _ in states]
    for i,s in enumerate(states):
        for y in range(3):
            u = (y,)+s
            x = -sum(a*b for a,b in zip(u,c)) % 3
            incoming[ids[u[:m]]].append((i,(x+y)*bits + (x==1)+(y==1)))
    counts = dict.fromkeys(ranks,0)
    for start in range(len(states)):
        v = [int(i==start) for i in range(len(states))]
        for r in range(1,top+1):
            v = [(v[i]<<d)+(v[j]<<e)+(v[k]<<f) for ((i,d),(j,e),(k,f)) in incoming]
            if r in counts:
                counts[r] += (v[start] >> ((2*r+2)*bits)) & mask
    return counts

ranks = tuple(range(5,33,3))
results = {r:[] for r in ranks}
for w in range(1,5):
    for c in product(range(3),repeat=w):
        if not c[0] or not c[-1] or sum(c)%3 != 1:
            continue
        good = [r for r in ranks if invertible(circulant(c,r))]
        if not good:
            continue
        for r,n in traces(c,good).items():
            if r in (5,8):
                P = block_poly(circulant(c,r),digits(r))
                assert n == P[(2*r+2)//3]
            if c == (1,1,1,1) and r == 5:
                print("width-four all-ones check:", n)
                assert n == 2490
            results[r].append((n,c))
            if n == 0:
                print("ZERO: cyclic",c,r)
for r,vals in results.items():
    print("cyclic r, invertible seeds, min(count,seed), max count:",r,len(vals),min(vals),max(vals)[0])
```
