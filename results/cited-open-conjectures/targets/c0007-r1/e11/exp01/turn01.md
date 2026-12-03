```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import hashlib
import numpy as np

def masks(n, fixed_last=False):
    pairs = list(combinations(range(n - int(fixed_last)), 2))
    E = np.zeros((n, n, 1 << len(pairs)), dtype=bool)
    ids = np.arange(E.shape[2], dtype=np.uint32)
    for k, (i, j) in enumerate(pairs):
        E[i,j] = (ids >> k) & 1
    if fixed_last:
        E[:n-1,n-1] = True
    return E

def features(E):
    n, _, h = E.shape
    valid = np.ones(h, bool)
    S, U, T, F = np.zeros((4,h), np.int16)
    for c,d in combinations(range(n),2):
        U |= E[c,d].astype(np.int16) << c
    for c,d,e in combinations(range(n),3):
        T |= (E[c,d] & E[c,e]).astype(np.int16) << e
    for b,c,d,e in combinations(range(n),4):
        S |= (E[b,e] & E[c,e] & E[c,d]).astype(np.int16) << b
    for b,c,d,e,f in combinations(range(n),5):
        F |= (E[b,f] & E[b,e] & E[c,e] & E[c,d]).astype(np.int16) << f
    for a,b,c,d,e,f in combinations(range(n),6):
        valid &= ~(E[a,f] & E[b,f] & E[b,e] & E[c,e] & E[c,d])
    return valid,S,U,T,F

@lru_cache(None)
def right(n,S,U):
    one = n - (S & ~1).bit_count() - 4
    two = -8
    for Q in range(1<<n):
        if (Q & (Q-1)) & S:
            continue
        c = (Q & U).bit_length() - 1
        newS = S | (Q & ((1<<max(0,c))-1))
        two = max(two,Q.bit_count()+n+1-(newS & ~1).bit_count()-8)
    return max(0,one,two)

@lru_cache(None)
def left(n,T,F):
    one = n-F.bit_count()-4
    two = -8
    for Q in range(1<<n):
        if Q & F:
            continue
        z = Q & T
        newF = F | (Q & -(2*(z & -z)) if z else 0)
        two = max(two,Q.bit_count()+n+1-newF.bit_count()-8)
    return max(0,one,two)

def no_red(E,k,vertices):
    ok = np.ones(E.shape[2],bool)
    for t in combinations(vertices,k):
        ok &= np.logical_or.reduce([E[i,j] for i,j in combinations(t,2)])
    return ok

def tab(n,fixed):
    E = masks(n,fixed)
    ok,S,U,T,F = features(E)
    R = np.full(len(ok),-1,np.int8)
    L = R.copy()
    for i in np.flatnonzero(ok):
        R[i] = right(n,int(S[i]),int(U[i]))
        if not fixed:
            L[i] = left(n,int(T[i]),int(F[i]))
    admiss = ok & no_red(E,5 if fixed else 4,range(6))
    print("n, total AP6-free, left histogram, right histogram:", n,ok.sum(),
          sorted(Counter(map(int,L[ok])).items()) if not fixed else None,
          sorted(Counter(map(int,R[ok])).items()))
    print("locally admissible:",admiss.sum(),"gain histogram:",
          sorted(Counter(map(int,(R if fixed else L)[admiss])).items()))
    return E,S,L,R,admiss

E,S,L,R,A = tab(6,False)
G,V,_,J,B = tab(7,True)
print("table SHA256 (signed bytes L6,R6,R7 concatenated):",
      hashlib.sha256(L.tobytes()+R.tobytes()+J.tobytes()).hexdigest())
for slack in (1,0):
    pairs = sum(int((A & (L==d)).sum()) * int((B & (J<=slack-d)).sum())
                for d in range(slack+1))
    print("budget, locally admissible end pairs:",90-slack,pairs)
    print("possible AP4 starts already witnessed within first six (bitmask, count):",
          sorted(Counter(map(int,S[A & (L<=slack)])).items()))
    for v in (0,1):
        ids = np.flatnonzero(A & (L==v))
        if ids.size:
            print("example left gain",v,"blue mask",hex(int(ids[0])))
    ids = np.flatnonzero(B & (J==0))
    if ids.size:
        print("example right gain 0, first six blue mask",hex(int(ids[0])),
              "plus all six edges to 25")
```
