```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np

start = monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = [x+2*(i in {2,5,6,12,14,15,17,24,29}) for i,x in enumerate(
    (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1))]
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
V = tuple(v for v in range(12) if v not in (0,3))
pairs = {v:[p for p in combinations(sorted(G[v]),2) if G.has_edge(*p)] for v in V}
length = {frozenset(e):l for e,l in zip(E,L)}

# An odd cycle of length <9 has length <=7. Contracting the disjoint
# connectors projects it to a nonempty closed trail of original paths.
# If that trail is nonsimple, it contains two edge-disjoint cycles,
# each of length >=4 before the connectors, already too long.
short = []
def dfs(s,path,d):
    for w in G[path[-1]]:
        h = d + length[frozenset((path[-1],w))]
        if h > 7:
            continue
        if w == s:
            if len(path)>=3 and path[1]<path[-1]:
                short.append((path,h))
        elif w>s and w not in path:
            dfs(s,path+(w,),h)
for s in G:
    dfs(s,(s,),0)
base = np.array([h for p,h in short],dtype=np.int16)
assert min(base)==4 and all(h%2==0 for h in base)
print("Projected short cycles:",dict(Counter(map(int,base))),flush=True)
cross = {}
for v in V:
    for c,pair in enumerate(pairs[v]):
        column = []
        for cycle,_ in short:
            if v not in cycle:
                column.append(0)
            else:
                j = cycle.index(v)
                column.append((cycle[j-1] in pair) ^ (cycle[(j+1)%len(cycle)] in pair))
        cross[v,c] = column

for s in (1,2,3):
    n = 12+s
    ls = list(product((1,3,5),repeat=s))
    lens = np.array(ls,dtype=np.int16)
    smaller = [[i for i,y in enumerate(ls) if y!=x and all(a<=b for a,b in zip(y,x))]
               for x in ls]
    unit = [sum((int(l==1)<<j) for j,l in enumerate(t)) for t in ls]
    W = [30+sum(t) for t in ls]
    offset = [sum(l//2 for l in t) for t in ls]

    B = ((np.arange(1<<n)[None,:] >> np.arange(n)[:,None])&1).astype(np.int16)
    both = B[:,None,:] & B[None,:,:]
    either = B[:,None,:] | B[None,:,:]
    terminal = B[list(V)+list(range(12,n))].sum(axis=0,dtype=np.int16)
    # Each entry is the exact private-path interior optimum for this
    # pair of endpoint bits, or a prohibitive penalty on a unit edge.
    relevant = []
    for i,((u,v),l) in enumerate(zip(E,L)):
        if l==1 or i in H:
            def contribution(a,b):
                if l==1:
                    return -100*both[a,b]
                return l//2 - (both[a,b] if l%2 else either[a,b])
            options = {(a,b):contribution(a,b) for a in (u,*range(12,n))
                       for b in (v,*range(12,n)) if a!=b}
            relevant.append((u,v,options))

    total = eligible = minimal = 0
    scores, min_scores, top_by_lengths = Counter(), Counter(), {}
    best = None
    original = Counter()
    for vs in combinations(V,s):
        # score excludes connector constants floor(l/2); switching
        # a connector from 3 to 1 also forbids selecting both endpoints.
        t0 = terminal.copy()
        forbidden = np.zeros(1<<n,dtype=np.uint8)
        for j,v in enumerate(vs):
            d = both[v,12+j]
            t0 -= d
            forbidden |= (d.astype(np.uint8)<<j)
        allowed = {b:np.flatnonzero((forbidden & b)==0).astype(np.int32)
                   for b in range(1,1<<s)}
        for cs in product(range(5),repeat=s):
            X = np.array([cross[v,c] for v,c in zip(vs,cs)],dtype=np.int16)
            values = base + lens@X
            ok = ~np.any(((values&1)!=0)&(values<9),axis=1)
            total += len(ls)
            if not np.any(ok):
                continue
            eligible += int(ok.sum())
            move = {(v,w):12+j for j,(v,c) in enumerate(zip(vs,cs)) for w in pairs[v][c]}
            score = t0.copy()
            for u,v,table in relevant:
                score += table[move.get((u,v),u),move.get((v,u),v)]
            cache = {}
            for i0 in np.flatnonzero(ok):
                i = int(i0)
                b = unit[i]
                if b not in cache:
                    cache[b] = int((score[allowed[b]] if b else score).max())
                A = cache[b]+offset[i]
                margin = 3*W[i]-7*A
                scores[margin] += 1
                if s==2 and ls[i]==(5,5):
                    original[A] += 1
                if not any(ok[h] for h in smaller[i]):
                    minimal += 1
                    min_scores[margin] += 1
                key = tuple(sorted(ls[i]))
                if key not in top_by_lengths or top_by_lengths[key][0]<margin:
                    top_by_lengths[key] = (margin,W[i],A)
                if best is None or margin>best[0]:
                    best = (margin,W[i],A,vs,[pairs[v][c] for v,c in zip(vs,cs)],ls[i])
                if margin>0:
                    print("STRICT FIXED-WEIGHT CANDIDATE",best,flush=True)
                    raise SystemExit
    if s==2:
        assert original=={18:40,19:1085}
    print("Splits:",s,"total:",total,"eligible:",eligible,"coordinatewise minimal eligible:",minimal)
    print("Eligible score histogram:",sorted(scores.items()),"minimal histogram:",sorted(min_scores.items()))
    print("Best (score,W,A,vertices,moved pairs,lengths):",best)
    print("Best per length multiset:",sorted(top_by_lengths.items()),"elapsed:",round(monotonic()-start,1),flush=True)
    del both,either,relevant,options
```
