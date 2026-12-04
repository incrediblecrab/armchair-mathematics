```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def add(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A)) + (m,)

def sub(A,S):
    I = list(bits(S))
    return tuple(sum(((A[i]>>j)&1)<<k for k,j in enumerate(I)) for i in I)

def comps(A):
    left = (1<<len(A))-1
    while left:
        s = left & -left
        while True:
            ns = s
            for i in bits(s):
                ns |= A[i]
            if ns == s:
                break
            s = ns
        yield s
        left ^= s

def p6count(A):
    def dfs(i,avail,k):
        ns = A[i]&avail
        if k == 5:
            return ns.bit_count()
        return sum(dfs(j,avail&~ns,k+1) for j in bits(ns))
    U = (1<<len(A))-1
    return sum(dfs(i,U^(1<<i),1) for i in range(len(A)))//2

def game(A,R,k):
    from itertools import combinations_with_replacement, product
    N = [a|(1<<i) for i,a in enumerate(A)]
    C = list(combinations_with_replacement(range(len(A)),k))
    idx = {c:j for j,c in enumerate(C)}
    W = []
    moves = []
    for c in C:
        w = R
        for i in c:
            w &= ~N[i]
        W.append(w)
        moves.append({idx[tuple(sorted(d))] for d in product(*(bits(N[i]) for i in c))})
    @lru_cache(None)
    def dil(s):
        return 0 if not s else dil(s&(s-1)) | N[(s&-s).bit_length()-1]
    tr = []
    while True:
        tr.append(sum(s.bit_count() for s in W))
        D = [dil(s) for s in W]
        V = []
        for w,ds in zip(W,moves):
            for j in ds:
                w &= D[j]
                if not w:
                    break
            V.append(w)
        if V == W:
            break
        W = V
    return tr, min(s.bit_count() for s in W), max(s.bit_count() for s in W)

II = tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
for m in (42,82,100,73,896,1590,1307,1197,9298,5220,3145):
    II = add(II,m)
I = (1,2,3,4,5,6,7,8,10,11,12,13)
H = sub(II,sum(1<<i for i in I))
U = (1<<12)-1
print("compact 12-core, incremental earlier-neighbor masks:",
      [a&((1<<i)-1) for i,a in enumerate(H)])
print("degrees", [a.bit_count() for a in H], "P6:",p6count(H),
      "2-cop unrestricted",game(H,U,2))
# Exact P6 count by growing paths once per mask; a single witness suffices to reject.
def p6(A):
    def dfs(i,avail,k):
        ns = A[i]&avail
        return bool(ns) if k == 5 else any(dfs(j,avail&~ns,k+1) for j in bits(ns))
    return any(dfs(i,((1<<len(A))-1)^(1<<i),1) for i in range(len(A)))

legal, failing = [], []
for m in range(1,1<<12):
    A = add(H,m)
    if not p6(add(A,1<<12)):
        legal.append(m)
        N = [a|(1<<i) for i,a in enumerate(A)]
        if any((u|w)&U == U for u,w in combinations(N,2)):
            continue
        tr,lo,hi = game(A,U,2)
        if lo:
            failing.append(m)
            print("12-core bad gateway",m,list(bits(m)),tr,lo,hi)
print("12-core legal/bad",len(legal),len(failing),flush=True)
m = sum(1<<i for i,j in enumerate(I) if j in (1,3,5,10))
A = add(add(H,m),1<<12)
print("14-vertex leaf graph: mask, P6 count, unrestricted 2, unrestricted 3:",
      m,p6count(A),game(A,(1<<14)-1,2),game(A,(1<<14)-1,3),flush=True)

# Cost out a complete census through order 11. Root a possible three-cop
# graph at a maximum-degree vertex v.  Its antineighborhood K has order <=7
# if degree >=3.  With v guarded, K must contain a non-one-cop-win component
# B; it is unique since two such components need at least eight vertices.
atlas = [[] for _ in range(8)]
for g in nx.graph_atlas_g():
    A = tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
    atlas[len(A)].append(A)

def rough(K,d):
    q = len(K)
    if max((a.bit_count() for a in K),default=0)>d or p6(K):
        return None
    difficult = [B for B in comps(K) if B.bit_count()>=4 and game(sub(K,B),(1<<B.bit_count())-1,1)[1]]
    if not difficult:
        return None
    assert len(difficult)==1
    B = difficult[0]
    masks = []
    for m in range(1<<q):
        if m.bit_count()>=d or any(K[i].bit_count()==d for i in bits(m)):
            continue
        A = add(K,m)
        if p6(add(A,1<<q)):
            continue
        if m&B:
            b = sub(K,B)
            mb = sum(((m>>i)&1)<<j for j,i in enumerate(bits(B)))
            if not game(add(b,mb),(1<<len(b))-1,1)[1]:
                continue
        masks.append(m)
    if not any(m&B for m in masks):
        return None
    return len(masks)

from math import comb
for n in range(8,12):
    for d in range(3,n-4):
        q = n-1-d
        if not (4<=q<=7):
            continue
        hist=Counter()
        for K in atlas[q]:
            t=rough(K,d)
            if t:
                hist[t]+=1
        est = sum(c*comb(t+d-1,d) for t,c in hist.items())
        print("census n,Delta, K count, max masks, raw mask multisets before degree/symmetry:",
              n,d,sum(hist.values()),max(hist,default=0),est,flush=True)
```
