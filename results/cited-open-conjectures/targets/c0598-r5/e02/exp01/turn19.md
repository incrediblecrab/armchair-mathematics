```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

# Produce a small, independently replayable certificate for the unbounded
# exclusion. Cover all P6-free, hub-bad ten-vertex templates by explicitly
# listed winning templates on the cycle plus just one or two vertices.
cycle = {(0,5)} | {(i,i+1) for i in range(5)}
matching = {(0,1),(2,3),(0,2),(1,3)}
colors = [(0,0,1,1,2,2),(0,0,1,1,2,3),(0,0,1,2,2,3)]
def graph(rs,h):
    n = 6+len(rs)
    N = [0]*n
    edges = cycle | {(i,6+j) for j,r in enumerate(rs) for i in range(6) if r>>i&1}
    edges |= {(6+i,6+j) for i,j in combinations(range(len(rs)),2)
              if h>>(j*(j-1)//2+i)&1}
    for i,j in edges:
        N[i] |= 1<<j
        N[j] |= 1<<i
    return tuple(N)
def haspath(N):
    def dfs(v,unused,left):
        nbr = N[v]&unused
        if left==1:
            return bool(nbr)
        rest = unused&~N[v]
        while nbr:
            b = nbr&-nbr
            nbr ^= b
            if dfs(b.bit_length()-1,rest,left-1):
                return True
        return False
    return any(dfs(v,((1<<len(N))-1)^(1<<v),5) for v in range(len(N)))

def add(N,r):
    n = len(N)
    return tuple(m|(((r>>v)&1)<<n) for v,m in enumerate(N))+(r,)

@lru_cache(None)
def kernel(S,rs,h):
    N = graph(rs,h)
    n = len(N)
    classes = [sum(1<<v for v,s in enumerate(S) if s==c) for c in range(4)]
    T = [r for r in range(1<<n) if any(r&m==m for m in classes)
         and not haspath(add(N,r))]
    # On a six-set with adjacent robber copies, their rows must be
    # unequal for an induced P6. Test every relevant unordered row
    # pair by the exact forbidden patterns on four old vertices.
    bad = np.zeros((64,16,16),bool)
    for p in permutations(range(6)):
        E = {tuple(sorted(t)) for t in zip(p,p[1:])}
        if (4,5) not in E:
            continue
        g = sum(1<<(j*(j-1)//2+i) for i,j in E if j<4)
        a,b = (sum(1<<i for i in range(4) if (i,z) in E) for z in (4,5))
        bad[g,a,b] = True
    R = np.array(T,dtype=int)
    K = np.ones((len(T),len(T)),bool)
    for I in combinations(range(n),4):
        g = sum(1<<(j*(j-1)//2+i) for i,j in combinations(range(4),2)
                if N[I[i]]>>I[j]&1)
        if bad[g].any():
            sig = sum(((R>>v)&1)<<i for i,v in enumerate(I))
            K &= ~bad[g,sig[:,None],sig[None,:]]
    P = list(combinations(range(n),3))
    D = [{i for i,r in enumerate(T) if not any(r>>v&1 for v in t)} for t in P]
    O = [m|(1<<i) for i,m in enumerate(N)]
    M = [[j for j,q in enumerate(P) if any(all(O[a]>>b&1 for a,b in zip(t,p))
                                              for p in permutations(q))] for t in P]
    return P,T,K,D,M

@lru_cache(None)
def cert(S,rs,h):
    P,T,K,D,M = kernel(S,rs,h)
    for depth in range(3):
        if any(not l for l in D):
            return depth,P[next(i for i,l in enumerate(D) if not l)]
        if depth<2:
            pre = [set(np.flatnonzero(K[:,sorted(l)].any(axis=1))) for l in D]
            D = [l.intersection(*(pre[j] for j in mv)) for l,mv in zip(D,M)]
    return None

for S in colors:
    J,K = sorted(set(range(4))-{S[0],S[3]})
    cls = (J,J,K,K)
    def opts(g):
        own = sum(1<<i for i in range(6) if S[i]==g)
        return [r for r in range(64) if not r&9 and r&own==own]
    corpus = []
    summary = Counter()
    for rs in product(*(opts(g) for g in cls)):
        if (rs[0],rs[2])>(rs[1],rs[3]):
            continue
        if haspath(graph(rs, sum(1<<(j*(j-1)//2+i) for i,j in matching))):
            summary["P6"] += 1
        elif all(r&2 for r in rs):
            summary["hub sees whole C4"] += 1
        else:
            corpus.append(rs)
    candidates = {}
    for idx,rs in enumerate(corpus):
        for k in (1,2):
            for I in combinations(range(4),k):
                items = tuple(sorted((cls[i],rs[i]) for i in I))
                h = int(k==2 and I in matching)
                key = items,h
                candidates.setdefault(key,set()).add(idx)
    # First try high-coverage rules. A failed trial certifies nothing.
    left = set(range(len(corpus)))
    rules = []
    while left:
        key = min(candidates,key=lambda k:(-len(candidates[k]&left),len(k[0]),k))
        covered = candidates.pop(key)&left
        assert covered
        items,h = key
        typ,rs = zip(*items)
        result = cert(S+typ,rs,h)
        if result is not None:
            depth,opening = result
            rules.append((items,h,depth,opening,len(covered)))
            left -= covered
    # Check that every graph in the corpus really contains a listed
    # colored induced template, independently of the cover bookkeeping.
    for rs in corpus:
        assert any(any(tuple(sorted((cls[i],rs[i]) for i in I))==items and
                       int(len(I)==2 and I in matching)==h
                       for I in combinations(range(4),len(items)))
                   for items,h,*_ in rules)
    print("C6 colors:",S,"templates:",dict(summary),"P6-free hub-bad:",len(corpus),
          "cover size:",len(rules),flush=True)
    print("rules: ((clique,cycle mask),...), mutual edge, depth, opening, new cases")
    for rule in rules:
        print(rule)
```
