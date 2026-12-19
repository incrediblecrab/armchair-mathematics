```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import combinations
from math import comb
import numpy as np

# Squarefree layers: tail mask t encodes (1,bit0(t),bit1(t),bit2(t)).
# First screen every pair of five-element masks, then scan arbitrary words
# over three distinct masks chosen by the smallest two-run counts.
masks = list(combinations(range(8), 5))
T = np.zeros((56,6,27,27), dtype=np.float64)
for j,M in enumerate(masks):
    for sub in range(32):
        chosen = [t for i,t in enumerate(M) if sub >> i & 1]
        l = len(chosen)
        x,y,z = [sum(t >> h & 1 for t in chosen) % 3 for h in range(3)]
        for u in range(3):
            for v in range(3):
                s = ((-l)%3)*9 + 3*u + v
                d = 9*((u+x)%3) + 3*((v+y)%3) + z
                T[j,l,s,d] += 1

def extend(A,B):
    # B is either one layer for each run, or a common last layer.
    out = np.zeros((len(A),A.shape[1]+5,27,27))
    for h in range(6):
        out[:,h:h+A.shape[1]] += A @ B[:,h:h+1]
    return out

def features(A,b,k,transpose):
    # For the left run, enumerate degrees in increasing order; for the
    # right run enumerate complementary degrees and transpose endpoints.
    a = (A.shape[1]-1)//5
    lo,hi = max(0,k-5*b),min(k,5*a)
    X = A[:,lo:hi+1]
    if transpose:
        X = X[:,::-1].swapaxes(-2,-1)
    return np.ascontiguousarray(X).reshape(len(A),-1)

P3 = extend(extend(T,T),T)
C = features(P3,3,18,False) @ features(P3,3,18,True).T
assert np.array_equal(C,C.T) and C.max() <= comb(30,18) < 2**53
i,j = min(combinations(range(56),2),key=lambda p:C[p])
h = min((h for h in range(56) if h not in (i,j)),
        key=lambda h:(C[i,h]+C[j,h],C[i,h],h))
alphabet = [i,j,h]
print("A^3 B^3: tested",C.size,"zero",int((C==0).sum()),
      "min",int(C.min()),"chosen masks",[(x,masks[x]) for x in alphabet],
      "pair scores",list(map(int,(C[i,j],C[i,h],C[j,h]))),flush=True)
B = T[alphabet]
del P3,T,C
P = {1:B}
for d in range(2,7):
    old = P[d-1]
    new = np.empty((3**d,5*d+1,27,27))
    for j in range(3):
        new[j::3] = extend(old,B[j:j+1])
    P[d] = new
# All entries through d=6 are exact: each <= 2^(5d).
# For final dot products all summands are nonnegative integers. If an
# output is <2^53 it and its partial sums/products are exact in binary64.
def digits(x,n):
    return ''.join(str((x//3**i)%3) for i in reversed(range(n)))

def direct(word):
    r = len(word)
    D = np.zeros((3*r+1,)+(3,)*r, dtype=np.int64)
    D[(0,)*(r+1)] = 1
    for i,c in enumerate(word):
        for t in masks[alphabet[int(c)]]:
            g = [0]*r
            g[i] = 1
            for b in range(3):
                g[(i+1+b)%r] = (t>>b)&1
            D[1:] += np.roll(D[:-1],tuple(g),axis=tuple(range(1,r+1)))
    return int(D[(3*r,)+(0,)*r])

for r in range(4,13):
    a,b = r//2,(r+1)//2
    k = 3*r
    Y = features(P[b],a,k,True)
    zeros, minval, word = 0,None,None
    for base in range(0,len(P[a]),32):
        X = features(P[a][base:base+32],b,k,False)
        F = X @ Y.T
        assert F.max() < 2**53
        zeros += int(np.count_nonzero(F==0))
        u,v = np.unravel_index(F.argmin(),F.shape)
        val = int(F[u,v])
        if minval is None or val<minval:
            minval,word = val,digits(base+int(u),a)+digits(int(v),b)
    if r<=6:
        assert direct(word)==minval
    print("squarefree r",r,"words",3**r,"zeros",zeros,"min",minval,
          "word",word,flush=True)
    del Y
    if zeros:
        break
```
