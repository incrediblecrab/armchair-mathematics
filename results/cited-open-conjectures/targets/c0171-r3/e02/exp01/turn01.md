```python
from itertools import combinations_with_replacement, permutations, product, groupby
from functools import cache
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

S = 10**12

@cache
def twice_weight_interval(a, b):
    f = isqrt(4*S*S // (a*b))
    return f, f + (f*f*a*b != 4*S*S)

def connected(h, links):
    seen = {0}
    for _ in range(h):
        for i,j in links:
            if j < h and (i in seen or j in seen):
                seen.update((i,j))
    return len(seen) == h

@cache
def leafscore(d, core):
    # Keeping whole links of a kernel spanning tree forces one cut on each
    # remaining link. A cut loses its cheapest edge weight.
    h = len(d)
    best = 0
    for mask in range(1, 1 << h):
        u = tuple((mask >> i) & 1 for i in range(h))
        score = sum((x-2)*y for x,y in zip(d,u))
        if score <= best:
            continue
        buckets = [[], [], []]
        for i,j,t in core:
            w = u[i]+u[j] if t == 1 else min(u[i],u[j]) if t == 2 else 0
            if w:
                buckets[w].append((i,j))
        parent = list(range(h))
        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for w in (2,1):
            for i,j in buckets[w]:
                a,b = root(i),root(j)
                if a == b:
                    score -= w
                else:
                    parent[a] = b
        best = max(best,score)
    return best

def make_graph(h, expanded):
    G = nx.Graph()
    G.add_nodes_from(range(h))
    fresh = h
    for i,j,t in expanded:
        path = [i] + list(range(fresh,fresh+t-1))
        fresh += t-1
        if j == h:
            j = fresh
            fresh += 1
        nx.add_path(G,path+[j])
    return G

def test(kmax):
    for k in range(2,kmax+1):
        for h in range(1,min(6,2*k//3)+1):
            types = tuple((i,j) for i in range(h) for j in range(i,h+1))
            perms = tuple(permutations(range(h)))
            nk = ng = survivors = violations = 0
            smallest = None
            for links in combinations_with_replacement(types,k):
                d = [0]*h
                for i,j in links:
                    d[i] += 1
                    if j < h:
                        d[j] += 1
                d = tuple(d)
                if min(d)<3 or tuple(sorted(d,reverse=True))!=d or not connected(h,links):
                    continue
                groups = tuple((key,len(tuple(g))) for key,g in groupby(links))
                keys = tuple(key for key,num in groups)
                sym = []
                for p in perms:
                    if any(d[i]!=d[p[i]] for i in range(h)):
                        continue
                    image = tuple(tuple(sorted((p[i],p[j] if j<h else h))) for i,j in keys)
                    imlinks = tuple(sorted(key for key,(_,num) in zip(image,groups) for _ in range(num)))
                    if imlinks < links:
                        break
                    if imlinks == links:
                        sym.append(tuple(keys.index(key) for key in image))
                else:
                    nk += 1
                    choices = []
                    for (i,j),num in groups:
                        lens = (3,4) if i==j else (1,2,3)
                        choices.append(tuple(ts for ts in combinations_with_replacement(lens,num)
                                             if j==h or i==j or ts.count(1)<=1))
                    for lengths in product(*choices):
                        if any(tuple(lengths[x] for x in perm)<lengths for perm in sym):
                            continue
                        expanded = tuple((i,j,t) for (i,j),ts in zip(keys,lengths) for t in ts)
                        core = tuple((i,j,t) for i,j,t in expanded if i<j<h)
                        l2 = leafscore(d,core)
                        n = h + sum((j==h)+t-1 for i,j,t in expanded)
                        C = Counter()
                        def add(a,b,m=1):
                            if m:
                                C[min(a,b),max(a,b)] += m
                        for i,j,t in expanded:
                            a,b = d[i],d[j] if j<h else 1
                            if t==1:
                                add(a,b)
                            else:
                                add(a,2)
                                add(2,b)
                                add(2,2,t-2)
                        lo = hi = S*(l2-n)
                        for (a,b),m in C.items():
                            x,y = twice_weight_interval(a,b)
                            lo += m*x
                            hi += m*y
                        ng += 1
                        if smallest is None or lo < smallest[0]:
                            smallest = (lo,hi,expanded,dict(C),l2,n)
                        if lo >= 0:
                            continue
                        R = sum(m/sp.sqrt(a*b) for (a,b),m in C.items())
                        if hi >= 0 and not bool(n-2*R > l2):
                            continue
                        survivors += 1
                        G = make_graph(h,expanded)
                        ecc = dict(nx.eccentricity(G))
                        rad = min(ecc.values())
                        if bool(R < rad):
                            violations += 1
                            print("PAPER VIOLATION",sorted(G.edges()),ecc,rad,R,
                                  "leaf score",l2,"edge types",dict(C),flush=True)
                    continue
            if smallest is not None:
                lo,hi,obj,C,l2,n = smallest
                print("links,branches",k,h,"kernels,graphs,survivors,violations",
                      nk,ng,survivors,violations,"min slack enclosure numerator",
                      (lo,hi),"denominator",S,"witness",obj,"counts",C,
                      "L-2,n",l2,n,flush=True)
        leafscore.cache_clear()

test(6)
```

