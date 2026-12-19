```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start = time.monotonic()

def canon(x):
    d = {}
    return tuple(d.setdefault(v, len(d)) for v in x)

@lru_cache(None)
def parts(s):
    return sorted({canon(x) for x in product(range(min(s, 4)), repeat=4)})

@lru_cache(None)
def extensions(s, h):
    P = parts(s)
    ix = {x:i for i,x in enumerate(P)}
    return tuple(np.array([ix[canon(x[:h]+(min(j, max(x)+1),)+x[h+1:])]
                           for x in P]) for j in range(min(s, 5)))

@lru_cache(None)
def sheet_lookup(s, h):
    k = len(parts(s))
    numbers = np.arange(1 << k, dtype=np.uint32)
    tab = np.zeros(len(numbers), dtype=np.uint16)
    ext = extensions(s, h)
    for i in range(k):
        mask = sum(1 << int(j) for j in {v[i] for v in ext})
        tab |= ((numbers & mask != 0).astype(np.uint16) << i)
    return tab

R = list(product(range(7), repeat=3))
ri = {x:i for i,x in enumerate(R)}
shift = {}
for h in range(4):
    for d in range(7):
        shift[h,d] = np.array([ri[tuple((x[j] + d*((j == h)-(h == 3))) % 7
                                         for j in range(3))] for x in R])
C = parts(4)
cext = [extensions(4,h) for h in range(4)]

@lru_cache(None)
def terminal(s):
    T = np.zeros((len(C), len(R)), dtype=np.uint16)
    for h in range(3):
        ii = [i for i,x in enumerate(C) if x[h] == x[3]]
        jj = [j for j,x in enumerate(R) if x[h] == 0]
        T[np.ix_(ii,jj)] |= sum(1 << k for k,x in enumerate(parts(s)) if x[h] == x[3])
    return T

def game(table, s):
    A = [d for d in range(7) if table[min(d,7-d)] == 2]
    E = [d for d in range(7) if table[min(d,7-d)] == 1]
    full = np.uint16((1 << len(parts(s))) - 1)
    T = terminal(s)
    def residues(X, h, D):
        if len(D) == 1:
            return X if D[0] == 0 else X[:,shift[h,D[0]]]
        Y = X[:,shift[h,D[0]]].copy()
        for d in D[1:]:
            Y |= X[:,shift[h,d]]
        return Y
    def pre(X,h):
        anysheet = sheet_lookup(s,h)[X]
        Y = residues(anysheet,h,range(7))
        if A or E:
            Z = residues(anysheet,h,A) if A else np.zeros_like(Y)
            if E:
                Z = Z | residues(X,h,E)
            for idx in cext[h]:
                Y |= Z[idx]
        return Y
    W = T.copy()
    for rounds in range(1,10000):
        B = T | (full ^ pre(full ^ W,3))
        V = pre(pre(pre(B,2),1),0)
        if np.all(V == full):
            return True, rounds
        if np.array_equal(V,W):
            return False, rounds
        assert np.all((W & V) == W)
        W = V
    raise RuntimeError("no fixed point")

def graph_path(tab,s):
    V = list(product(range(4),range(7),range(s)))
    n = len(V)
    adj = []
    for u,(i,a,t) in enumerate(V):
        m = 0
        for v,(j,b,w) in enumerate(V):
            d = (b-a)%7
            z = tab[min(d,7-d)]
            if u != v and (i == j or z == 2 or (z == 1 and t == w)):
                m |= 1 << v
        adj.append(m)
    allv = (1 << n)-1
    reached = frontier = 1
    while frontier:
        b = frontier & -frontier
        frontier ^= b
        add = adj[b.bit_length()-1] & ~reached
        reached |= add
        frontier |= add
    assert reached == allv
    # Canonical fresh names separately for the clique and sheet indices.
    masks = {(i,t): sum(1 << v for v,(j,b,w) in enumerate(V) if j<=i and w<=t)
             for i in range(1,5) for t in range(1,s+1)}
    @lru_cache(maxsize=60000)
    def dfs(u,allowed,depth,imax,tmax):
        poss = adj[u] & allowed & masks[imax+1,tmax+1]
        if depth == 5:
            return ((poss & -poss).bit_length()-1,) if poss else None
        new = allowed & ~(adj[u] | (1 << u))
        while poss:
            b = poss & -poss
            poss ^= b
            v = b.bit_length()-1
            j,_,t = V[v]
            tail = dfs(v,new,depth+1,max(imax,j),max(tmax,t))
            if tail is not None:
                return (v,)+tail
        return None
    tail = dfs(0,allv,1,0,0)
    if tail is not None:
        w = (0,)+tail
        assert len(set(w)) == 6 and all(bool(adj[u] & (1 << v)) == (j == i+1)
                  for i,u in enumerate(w) for j,v in enumerate(w) if i<j)
        return tuple(V[u] for u in w)

def threshold(test,top):
    if not test(top):
        return 99
    lo,hi = 1,top
    while lo < hi:
        m = (lo+hi)//2
        if test(m):
            hi = m
        else:
            lo = m+1
    return lo

# Exhaust all nonzero distance-symmetric, clique-pair-independent tables.
# Digit for cyclic distance d: 0=absent, 1=equal sheet only, 2=all sheets.
hist = Counter()
examples = {}
for tab in product(range(3),repeat=4):
    if not any(tab):
        continue
    g = threshold(lambda s: not game(tab,s)[0],5)
    p = threshold(lambda s: graph_path(tab,s) is not None,6)
    hist[g,p] += 1
    if (g,p) not in examples:
        examples[g,p] = (tab,graph_path(tab,p) if p != 99 else None)
        print("first",g,p,examples[g,p],flush=True)
    if g < p:
        print("CANDIDATE",tab,g,p,flush=True)
print("hist [99=infinity]",sorted(hist.items()),"seconds",round(time.monotonic()-start,2))
```
