```python
from itertools import product, combinations
from functools import reduce
from math import gcd
from collections import Counter
import numpy as np

L = 11
A = np.array([[int(3 <= (i-j)%L <= 8) for j in range(L)] for i in range(L)])
cross = np.array([[int((i<2) != (j<2)) for j in range(L)] for i in range(L)])*A
Q = 4*np.ones_like(A)-6*A-3*cross
V = [[1]*L]
for c in product(range(2), repeat=L):
    if (c[0]+c[1] == 1 and all(c[i]+c[(i+1)%L] >= 1 for i in range(L))
        and all(not c[i] or not (c[(i-1)%L] and c[(i+1)%L]) for i in range(L))):
        V.append([2*a for a in c])
V = np.array(V)
B = V@Q
G = B@V.T

def makeP(i,j):
    H = Q[np.ix_([i,j],[i,j])]
    X = []
    for a,b in B[:,[i,j]]:
        for x,y in [(0,0),(-3*a,0),(0,-3*b),(-4*a-2*b,-2*a-4*b)]:
            g,h = 12*a+4*x-2*y,12*b-2*x+4*y
            if min(x,y,g,h) >= 0 and x*g+y*h == 0:
                X.append((x,y))
                break
        else:
            raise AssertionError
    X = np.array(X)
    return 144*G-X@H@X.T

def certify(P, limit=50000):
    # Rays are integer combinations of the original 19 generators.
    # A nonnegative Gram row can be deleted when testing copositivity.
    # For a negative pair split its cone using the sum of the two rays.
    eye = np.eye(len(P),dtype=object)
    todo = [(P.astype(object),eye,0)]
    stats = Counter()
    while todo:
        M,R,d = todo.pop()
        stats["nodes"] += 1
        stats["depth"] = max(d,stats["depth"])
        keep = np.flatnonzero(np.any(M<0,axis=1))
        if not len(keep):
            stats["leaves"] += 1
            continue
        M,R = M[np.ix_(keep,keep)],R[keep]
        diag = np.diag(M)
        if min(diag)<0:
            k = int(np.argmin(diag))
            return "negative",stats, (R[k].tolist(),int(diag[k]))
        if d>=50 or stats["nodes"]>=limit:
            return "incomplete",stats,(len(M),int(M.min()),diag.tolist())
        neg = [(i,j) for i in range(len(M)) for j in range(i) if M[i,j]<0]
        i,j = max(neg, key=lambda ij: float(M[ij]**2 / max(1,diag[ij[0]]*diag[ij[1]])))
        u = R[i]+R[j]
        g = reduce(gcd,u)
        u //= g
        row = (M[i]+M[j])//g
        newdiag = (diag[i]+diag[j]+2*M[i,j])//(g*g)
        for k in (i,j):
            T,S = M.copy(),R.copy()
            S[k] = u
            T[k,:] = row
            T[:,k] = row
            T[k,k] = newdiag
            todo.append((T,S,d+1))
    return "certified",stats,None

for i,j in combinations(range(2,L),2):
    if A[i,j]:
        status,stats,info = certify(makeP(i,j))
        print((i,j),status,dict(stats),info,flush=True)
```
