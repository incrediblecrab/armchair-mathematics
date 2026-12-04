```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"
import itertools
from functools import lru_cache
import numpy as np
import networkx as nx
from sympy import prevprime

# Icosahedron minus the apex above the cycle 0,1,2,3,4.
# Spokes, directed away from hub 0: (1,2) and (4,3).
faces = []
for i in range(5):
    faces += [(i,(i+1)%5,5+i), (i,5+i,5+(i-1)%5), (10,5+i,5+(i+1)%5)]
pc = np.array([a.bit_count() for a in range(16)], np.uint8)
cap = np.where(pc >= 3, 15, np.arange(16))
states = []
lut = np.full((4,4,16,16), -1, np.int32)
for x,y in itertools.product(range(4), repeat=2):
    # Middle vertex sees hub and endpoint; endpoint sees middle vertex.
    for a,b in itertools.product(range(16), repeat=2):
        if (a == 15 or pc[a] <= 2) and (b == 15 or pc[b] <= 2) and \
           a & 1 and a & (1<<y) and b & (1<<x):
            lut[x,y,a,b] = len(states)
            states.append((x,y,a,b))
d = len(states)
K = np.array([[x==u and y==v and (a|s).bit_count()>=3 and (b|t).bit_count()>=3
               for u,v,s,t in states] for x,y,a,b in states], dtype=np.float64)
terms = [(15,1),(3,-3),(6,-3),(1,2),(2,6)]

def profile(mark):
    adj = [set() for _ in range(11 + (mark is not None))]
    for j,f in enumerate(faces):
        for u,v in itertools.combinations(f,2):
            adj[u].add(v); adj[v].add(u)
        if j == mark:
            adj[11].update(f)
            for u in f: adj[u].add(11)
    n = len(adj)
    D = np.zeros(16*d*d, np.int64)
    alone = 0
    for start in range(0, 4**(n-1), 1<<17):
        z = np.arange(start,min(start+(1<<17),4**(n-1)),dtype=np.int64)
        c = [np.zeros(len(z),np.uint8)] + [((z>>(2*j))&3).astype(np.uint8) for j in range(n-1)]
        bits = [np.uint8(1)<<col for col in c]
        seen = [np.bitwise_or.reduce([bits[u] for u in a],axis=0) for a in adj]
        ok = np.ones(len(z),bool)
        for u in range(5,n):
            ok &= pc[seen[u]] >= min(3,len(adj[u]))
        l = lut[c[1],c[2],cap[seen[1]],cap[seen[2]]]
        r = lut[c[4],c[3],cap[seen[4]],cap[seen[3]]]
        assert l.min()>=0 and r.min()>=0
        key = (seen[0].astype(np.int32)*d+l)*d+r
        D += np.bincount(key[ok],minlength=len(D))
        for u in range(5): ok &= pc[seen[u]]>=3
        alone += int(ok.sum())
    D = D.reshape(16,d,d)
    mats = []
    for h,_ in terms:
        C = D[[i for i in range(16) if i & ~h == 0]].sum(axis=0).astype(np.float64)
        mats.append((K @ C, K @ C.T))
    return mats, alone, int(D.sum()), n

def necklaces(k):
    return sorted({min(w[i:]+w[:i] for i in range(k))
                   for w in itertools.product(range(2),repeat=k)})

def ring_counts(mats,words,n):
    # Exact integer matrix products by CRT. Each double dot product sums at
    # most d*(p-1)^2 < 2^53; reduce before the next multiplication.
    res = [0]*len(words)
    modulus, p = 1, (1<<21)
    bound = 4**(max(map(len,words))*(n-3))  # number of hub-pinned maps
    while modulus <= bound:
        p = int(prevprime(p))
        assert d*(p-1)**2 < 2**53
        ans = [0]*len(words)
        for (_,coef),(A,B) in zip(terms,mats):
            @lru_cache(None)
            def prod(w):
                if len(w)==1:
                    return (A if w[0]==0 else B) % p
                m = len(w)//2
                return (prod(w[:m]) @ prod(w[m:])) % p
            for j,w in enumerate(words):
                m = len(w)//2
                X,Y = prod(w[:m]),prod(w[m:])
                # trace(XY); reduce the column sums before the final sum.
                tr = int(((X*Y.T).sum(axis=0)%p).sum()) % p
                ans[j] += coef*tr
            prod.cache_clear()
        inv = pow(modulus,-1,p)
        res = [a + modulus*((b-a)*inv%p) for a,b in zip(res,ans)]
        modulus *= p
    assert all(0<=a<=4**(len(w)*(n-3)) for a,w in zip(res,words))
    return [4*a for a in res]

for mark in (None, 3):  # face 3 is (1,2,6), reflected to the other spoke
    mats,alone,private,n = profile(mark)
    print("mark,spoke states,sector private-pass/pinned standalone:",mark,d,private,alone,flush=True)
    if mark is None:
        assert alone == 55530 and all(np.array_equal(A,B) for A,B in mats)
    words = [w for k in (5,7) for w in (necklaces(k) if mark is not None else [(0,)*k])]
    vals = ring_counts(mats,words,n)
    for k in (5,7):
        rows = [(v,''.join(map(str,w))) for v,w in zip(vals,words) if len(w)==k]
        print("k,order,rotation reps,distinct counts,zeros,min,max:",
              k,1+k*(n-3),len(rows),len({v for v,w in rows}),
              sum(v==0 for v,w in rows),min(rows),max(rows),flush=True)

for name,g6,v in [("H",b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",7),
                  ("L",b"QhfBKWFAWD`B?bA@b?GCFK_Nw??",4)]:
    g = nx.from_graph6_bytes(g6)
    planar,em = nx.check_planarity(g)
    print(name,"planar/order/deleted/rim:",planar,len(g),v,list(em.neighbors_cw_order(v)))
```

