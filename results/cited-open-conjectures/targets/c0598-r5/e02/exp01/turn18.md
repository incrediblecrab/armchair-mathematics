```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

# Minimize the antipodal-guard certificate: delete witness vertices
# from the information available to BOTH players, not merely from the
# cops' move destinations. Only C4s with a vertex missing hub 1 matter.
C = {(0,5)} | {(i,i+1) for i in range(5)}
W = {(0,1),(2,3),(0,2),(1,3)}
colors = [(0,0,1,1,2,2),(0,0,1,1,2,3),(0,0,1,2,2,3)]
def code(E,I):
    return sum(1 << (j*(j-1)//2+i) for i,j in combinations(range(len(I)),2)
               if (I[i],I[j]) in E)

p6 = np.zeros(32768,bool)
for p in permutations(range(6)):
    p6[code({tuple(sorted(e)) for e in zip(p,p[1:])},range(6))] = True
one = p6[np.arange(1024)[:,None] | (np.arange(32)[None,:]<<10)]
two = p6[np.arange(64)[:,None,None] | (np.arange(16)[None,:,None]<<6)
         | (np.arange(16)[None,None,:]<<10) | (1<<14)]
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

@lru_cache(None)
def tables(n):
    rows = np.arange(1<<n)
    sig = {I:sum(((rows>>v)&1)<<i for i,v in enumerate(I))
           for k in (4,5) for I in combinations(range(n),k)}
    P = np.array(list(combinations(range(n),3)))
    return rows,sig,P,np.sum(1<<P,axis=1)

@lru_cache(None)
def check(S,rs,h):
    n = len(S)
    V = range(n)
    E = C | {(i,j+6) for j,r in enumerate(rs) for i in range(6) if r>>i&1}
    E |= {(i+6,j+6) for i,j in combinations(range(len(rs)),2)
          if h>>(j*(j-1)//2+i)&1}
    if any(p6[code(E,I)] for I in combinations(V,6)):
        return "P6"
    masks,sig,P,pms = tables(n)
    own = [sum(1<<v for v in V if S[v]==c) for c in range(4)]
    valid = np.logical_or.reduce([(masks&m)==m for m in own])
    for I in combinations(V,5):
        tab = one[code(E,I)]
        if tab.any():
            valid &= ~tab[sig[I]]
    rows = np.flatnonzero(valid)
    D = [pack((rows&m)==0) for m in pms]
    if not all(D):
        return 0
    legal = np.ones((len(rows),len(rows)),bool)
    for I in combinations(V,4):
        tab = two[code(E,I)]
        if tab.any():
            t = sig[I][rows]
            legal &= ~tab[t[:,None],t[None,:]]
    replies = list(map(pack,legal))
    # For each possible destination formation, which current rows admit
    # an adjacent safe reply? Intersect over the cops' legal choices.
    A = np.eye(n,dtype=bool)
    for i,j in E:
        A[i,j] = A[j,i] = True
    M = np.zeros((len(P),len(P)),bool)
    for a,b,c in permutations(range(3)):
        M |= A[P[:,0,None],P[None,:,a]] & A[P[:,1,None],P[None,:,b]] & A[P[:,2,None],P[None,:,c]]
    moves = [np.flatnonzero(r) for r in M]
    for depth in (1,2):
        pre = {d:sum(1<<i for i,r in enumerate(replies) if r&d) for d in set(D)}
        nxt = D.copy()
        for i,js in enumerate(moves):
            for j in js:
                nxt[i] &= pre[D[j]]
            if not nxt[i]:
                return depth
        D = nxt
    return "open"

for S in colors:
    J,K = sorted(set(range(4))-{S[0],S[3]})
    cls = (J,J,K,K)
    def opts(g):
        own = sum(1<<i for i in range(6) if S[i]==g)
        return [r for r in range(64) if r&9==0 and r&own==own]
    def sub(rs,I):
        return check(S+tuple(cls[i] for i in I),tuple(rs[i] for i in I),code(W,I))
    for g in (J,K):
        print("coloring",S,"outside clique",g,"single-vertex statuses",
              [(r,check(S+(g,),(r,),0)) for r in opts(g)],flush=True)
    hist = Counter()
    hardest = {}
    for rs in product(*(opts(g) for g in cls)):
        if (rs[0],rs[2])>(rs[1],rs[3]):
            continue
        if all(r&2 for r in rs):
            hist["not needed: complete to hub"] += 1
            continue
        # The local certificate can be a P6 or a universally winning cop
        # strategy. Try smaller projections first, including the bare cycle.
        for k in range(5):
            answers = [sub(rs,I) for I in combinations(range(4),k)]
            if "P6" in answers:
                hist[k,"P6"] += 1
                break
            won = [a for a in answers if isinstance(a,int)]
            if won:
                hist[k,"cops",min(won)] += 1
                if k>=3:
                    hardest.setdefault((k,min(won)),rs)
                break
        else:
            hist["unclosed"] += 1
    print("minimum retained C4 vertices among hub-bad templates:",dict(hist),
          "examples requiring >=3:",hardest,flush=True)
    assert hist["unclosed"]==0
```
