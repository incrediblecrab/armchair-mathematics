```python
from itertools import product, combinations
from math import gcd
import numpy as np

def digits(n):
    pw = 3**np.arange(n, dtype=np.int64)
    return ((np.arange(3**n)[:,None] // pw) % 3).astype(np.int16), pw

def nonsingular(A):
    A = A.copy() % 3
    for j in range(len(A)):
        nz = np.flatnonzero(A[j:,j])
        if not len(nz):
            return False
        i = j + int(nz[0])
        A[[i,j]] = A[[j,i]]
        A[j] = A[j]*A[j,j] % 3
        A[j+1:] = (A[j+1:] - A[j+1:,j,None]*A[j]) % 3
    return True

Y, _ = digits(3)
cols = Y[Y.sum(axis=1)%3 == 1]
v = []
for B in combinations(cols,3):
    M = np.stack(B,axis=1)
    if nonsingular(M):
        X = (-Y @ M.T) % 3
        L = (X+Y).sum(axis=1)
        W = 1 << ((X==1).sum(axis=1)+(Y==1).sum(axis=1))
        v.append(int(W[L==6].sum()))
print("dimension-three mixed-block check: bases,min,max at degree 2:",len(v),min(v),max(v))

for r in (5,8,11):
    Y, pw = digits(r)
    idx = np.arange(r)
    units = [u for u in range(r) if gcd(u,r)==1]
    actions = np.array([(u*idx+j)%r for u in units for j in range(r)])
    codes = np.arange(len(Y))
    least = codes.copy()
    for j in range(1,r):
        least = np.minimum(least,np.roll(Y,j,axis=1) @ pw)
    multiplicities = np.bincount(least,minlength=len(Y))
    Z = Y[multiplicities!=0].copy()
    mult = multiplicities[multiplicities!=0]
    sy = Z.sum(axis=1)
    ey = (Z==1).sum(axis=1)
    binary = Z.max(axis=1)<=1
    allowed = codes[Y.sum(axis=1)%3==1]
    seen = np.zeros(len(Y),dtype=bool)
    orbits = matrices = no_binary = 0
    best = None
    worst = 0
    for code in allowed:
        if seen[code]:
            continue
        c = Y[code]
        orbit = np.unique(c[actions] @ pw)
        seen[orbit] = True
        M = c[(idx[:,None]-idx)%r]
        if not nonsingular(M):
            continue
        matrices += len(orbit)
        orbits += 1
        X = (-Z @ M.T) % 3
        hit = (sy+X.sum(axis=1)==2*r+2)
        W = mult << (ey+(X==1).sum(axis=1))
        n = int(W[hit].sum())
        if best is None or n < best[0]:
            best = (n,tuple(map(int,c)))
        worst = max(worst,n)
        if not (hit & binary).any():
            no_binary += len(orbit)
        if not n:
            print("ZERO: full cyclic first column",c.tolist(),"r",r,flush=True)
            break
    print("full cyclic rank, invertible first columns, affine index orbits, N min/seed, max, first columns without binary witness:",
          r,matrices,orbits,best,worst,no_binary,flush=True)

# For an interval of t ones, if both the interval and its complement
# have size >= w-1, each paired boundary sees a prefix and suffix of c.
# Since their sum is 1 mod 3, their forced x digits sum to exactly 2.
for w in range(1,11):
    r = next(r for r in range(max(5,3*w-1),3*w+5) if r%3==2)
    t = (2*r+2)//3
    y = (np.arange(r)<t).astype(np.int16)
    shifts = np.array([np.roll(y,j) for j in range(w)])
    C, _ = digits(w)
    C = C[(C.sum(axis=1)%3==1) & (C[:,0]!=0) & (C[:,-1]!=0)]
    X = (-C @ shifts)%3
    assert np.all(t+X.sum(axis=1)==2*r+2)
    print("interval certificate width, first covered rank, seeds checked:",w,r,len(C))
```
