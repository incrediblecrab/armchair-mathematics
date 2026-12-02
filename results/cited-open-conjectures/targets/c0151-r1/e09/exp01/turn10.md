```python
import time
from collections import Counter
from itertools import combinations
from math import gcd

import networkx as nx
import numpy as np

start = time.monotonic()
G = nx.from_graph6_bytes(br"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{")
t = np.array([272,197,759,720,1064,998,1200,768,811,177,
              215,665,783,794,712,1079,1078,820,941,1029],dtype=np.int64)
B = nx.to_numpy_array(G,dtype=np.int64)
H = 1-B
w = t*t
h = len(w)
assert max(map(len,nx.find_cliques(G))) == 4
stats = Counter()
miss = []
record = None
d = 256
prec = 10**8
# Prove a strict uniform gap, not just absence of a crossing.
# Target P/n^2 <= 9/16 - 1/100000.
slack = 16*prec//100000
I = np.eye(4,dtype=np.int64)
subs = [s for k in (3,4) for s in combinations(range(4),k)]

def det(A):
    if len(A)==1:
        return A[0][0]
    if len(A)==2:
        return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,x in enumerate(A[0]) if x)

def certify(K):
    # For symmetric integer K: is x'Kx <= 0 for ALL nonnegative x?
    # A positive simplex maximum of minimal support has K_S y = 1
    # with y>0 and K_S nonsingular. Otherwise a null vector has zero
    # sum, and we can shrink the support at the same positive value.
    if K.max() <= 0:
        return True
    A = [[int(v) for v in row] for row in K]
    if any(A[i][i]>0 for i in range(4)):
        return False
    for i,j in combinations(range(4),2):
        if A[i][j]>0 and A[i][j]**2>A[i][i]*A[j][j]:
            return False
    for s in subs:
        M = [[A[i][j] for j in s] for i in s]
        if max(map(max,M))<=0:
            continue
        a = det(M)
        if a and all(a*det([row[:j]+[1]+row[j+1:] for row in M])>0
                     for j in range(len(s))):
            return False
    return True

def forms(u):
    r = np.sqrt(u/sum(u))
    ans = []
    for A,sg in ((B,-1),(H,1)):
        a,V = np.linalg.eigh(A*np.outer(r,r))
        keep = sg*a>1e-8
        R = (A @ (r[:,None]*V[:,keep])) / np.sqrt(sg*a[keep])
        # Only zero/small-mass rows need control on nearly singular faces.
        R /= np.maximum(1,np.linalg.norm(R,axis=1)/6)[:,None]
        R = np.rint(d*R).astype(np.int64)
        T = d*d*A-sg*(R@R.T)
        assert np.max(abs(T)) < 10**7
        ans.append(16*T*T + d**4*((12*B-9) if sg==1 else -9))
    return ans

common = forms(w) + forms(np.ones(h)) + [(16*B-9)*d**4]

def cover(S):
    global record
    rest = w.copy()
    rest[list(S)] = 0
    b = int(rest.sum())
    U = np.zeros((h,4),dtype=np.int64)
    U[S,range(3)] = b
    U[:,3] = rest
    Uo = U.astype(object)
    denom = b*b*d**4
    pool = []
    def add(items):
        for T in items:
            M = Uo.T @ T.astype(object) @ Uo
            # Integer coefficient-wise upper bound; positive rescaling.
            pool.append(np.array(-((-prec*M)//denom)+slack,dtype=np.int64))
    add(common)
    def fitted(x):
        weight = U@x
        if not weight.any():
            return
        add(forms(weight))
    todo = [(I,0)]
    visited = 0
    while todo:
        V,depth = todo.pop()
        visited += 1
        if visited>350 or time.monotonic()-start>228:
            return False
        norm = V.sum(axis=1)
        geo = V/norm[:,None]
        def restrict(M):
            if int(max(norm))**2*int(np.max(abs(M))) >= 2**61:
                vv = V.astype(object)
                return vv@M.astype(object)@vv.T
            return V@M@V.T
        def choose(mats):
            # Test every candidate with exact determinants; try promising
            # ones first. A failed mixed coefficient is not a failed cone.
            items = [(restrict(M),M) for M in mats]
            ranked = sorted(items,key=lambda q: float(
                (np.array(q[0],dtype=float)/np.outer(norm,norm)).max()))
            for K,M in ranked:
                if certify(K):
                    return True
            return False
        if choose(pool):
            stats["exact leaves"] += 1
            continue
        pivot = geo.mean(axis=0)
        fitted(pivot)
        if choose(pool[-2:]):
            stats["exact leaves"] += 1
            continue
        if depth==0:
            old = len(pool)
            for x in ([1,1,1,0],[1,1,1,3],[1,1,1,12],[0,0,0,1]):
                fitted(np.array(x,dtype=float))
            if choose(pool[old:]):
                stats["exact leaves"] += 1
                continue
        if depth>=24:
            return False
        # Bisect the actual longest edge at its normalized midpoint.
        i,j = max(combinations(range(4),2),key=lambda q:
                  np.linalg.norm(geo[q[0]]-geo[q[1]]))
        a,c = int(norm[i]),int(norm[j])
        g = gcd(a,c)
        mid = (c//g)*V[i]+(a//g)*V[j]
        mid //= np.gcd.reduce(mid)
        for k in (i,j):
            Q = V.copy()
            Q[k] = mid
            todo.append((Q,depth+1))
        stats["greatest depth"] = max(stats["greatest depth"],depth+1)
    if record is None or visited>record[0]:
        record=(visited,S)
    return True

for S in combinations(range(h),3):
    if time.monotonic()-start>228:
        break
    if cover(S):
        stats["proved"]+=1
    else:
        miss.append(S)
    stats["attempted"]+=1
print("exact upper target", "56249/100000", "counts", dict(stats),
      "heaviest completed tree",record,"unresolved",len(miss),
      "examples",miss[:10],"unattempted",1140-stats["attempted"],
      "seconds",round(time.monotonic()-start,1))
```
