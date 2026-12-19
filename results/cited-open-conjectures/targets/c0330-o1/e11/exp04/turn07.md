```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, gcd, prod
import networkx as nx

# Can the rank criterion give a uniform positive certificate for a whole
# parameter slice? Remove universal padding, but impose NO upper bound on s.
atlas = nx.graph_atlas_g()

def edge(a, b):
    return (a, b) if a < b else (b, a)

@lru_cache(None)
def orders(k, forbidden):
    return tuple(p for p in permutations(range(k)) if p[0] < p[-1] and
                 all(edge(a,b) not in forbidden for a,b in zip(p,p[1:])))

@lru_cache(None)
def paths(k, live):
    S = tuple(sorted({v for e in live for v in e}))
    if len(S) > k:
        return S, ()
    ix = {v:i for i,v in enumerate(S)}
    return S, orders(k, frozenset((ix[a],ix[b]) for a,b in live))

def repair_data(k, m, n, E):
    by_mark = defaultdict(list)
    for O in combinations(range(n), m-k):
        live = frozenset(e for e in E if all(v not in O for v in e))
        if paths(k, live)[1]:
            return None
        for e in live:
            S, ps = paths(k, live-{e})
            if ps:
                by_mark[e].append((O,S,ps))
    return by_mark if by_mark.keys() == E else None

def primitive(v):
    d = gcd(*v)
    return tuple(x//d for x in v) if d else tuple(v)

def insert(B, v):
    for i,w in sorted(B.items()):
        if v[i]:
            a,b = w[i],v[i]
            v = primitive([a*x-b*y for x,y in zip(v,w)])
    i = next((i for i,x in enumerate(v) if x),None)
    if i is not None:
        B[i] = primitive(v)

def rank(k, m, n, E, data):
    coords = tuple(combinations(range(m),2))
    @lru_cache(None)
    def val(T,e):
        a,b = e
        return (b-a)*prod((a-t)*(b-t) for t in T)
    @lru_cache(None)
    def row(T):
        return tuple(val(T,e) for e in coords)
    B = {}
    seen = set()
    for e in sorted(E):
        for O,S,ps in data[e]:
            for pad in combinations(sorted(set(range(n))-set(O)-set(S)), k-len(S)):
                labels = S+pad
                bank = set(O)|set(labels)
                for perm in ps:
                    p = [labels[i] for i in perm]
                    T = tuple(tuple(sorted(bank-{a,b})) for a,b in zip(p,p[1:]))
                    key = (e,tuple(sorted(T)))
                    if key in seen:
                        continue
                    seen.add(key)
                    z = [val(t,e) for t in T]
                    i = next(i for i,x in enumerate(z) if x)
                    assert all(val(t,f)==0 for t in T for f in E if f!=e)
                    for j,t in enumerate(T):
                        if j!=i:
                            insert(B,[z[i]*x-z[j]*y for x,y in zip(row(t),row(T[i]))])
                    if len(B)==comb(m,2)-len(E):
                        return len(B)
    assert len(B)+len(E)<=comb(m,2)
    return len(B)

def all_cores(k, m):
    # Anchor one repair. After removing its <=1 outsider, all original F
    # edges lie on at most k+2 vertices (path support plus mark endpoints).
    # If present, the outsider can use ANY neighbors there and d fresh leaves;
    # all other vertices are F-isolates. Delta(F)<=m-1 by a clique repair.
    for A in atlas:
        h = len(A)
        if not 2 <= h <= k+2 or min(dict(A.degree()).values())==0:
            continue
        base = frozenset(edge(a,b) for a,b in A.edges)
        if len(base)>comb(k-1,2)+1 or paths(k,base)[1]:
            continue
        if not any(paths(k,base-{e})[1] for e in base):
            continue
        if m==k:
            yield base
            continue
        assert m==k+1
        for j in range(min(m-1,h)+1):
            for N in combinations(range(h),j):
                for d in range(m-j):
                    yield base | {(v,h) for v in N} | {(h,h+1+i) for i in range(d)}

def census(k,m):
    path_min = min(A.number_of_edges() for A in atlas if len(A)==m and
                   repair_data(k,m,m,frozenset(edge(a,b) for a,b in nx.non_edges(A))) is not None)
    classes = defaultdict(list)
    hist = Counter()
    by_min_s = Counter()
    seen = set()
    for E in all_cores(k,m):
        if E in seen:
            continue
        seen.add(E)
        deg = Counter(v for e in E for v in e)
        if max(deg.values())>=m:
            continue
        g = nx.Graph()
        g.add_edges_from(E)
        key = tuple(sorted(deg.values()))
        if any(nx.is_isomorphic(g,h) for h in classes[key]):
            continue
        n = max(m+4,len(g))
        assert set(g)==set(range(len(g)))
        data = repair_data(k,m,n,E)
        if data is None:
            continue
        classes[key].append(g)
        r = rank(k,m,n,E,data)
        hist[len(E),r] += 1
        by_min_s[n-m] += 1

    # Larger hosts with this core just add universal vertices to G. Old
    # placements extend by putting the new vertices in the center, leaving
    # their outside sets T and their rank certificate literally unchanged.
    # Conversely a universal vertex can always be swapped into a target's
    # center before removing it, in the original host or in a repair.
    print("k,m,path_sat", (k,m,path_min), "cores_by_smallest_s", sorted(by_min_s.items()),
          "min_rank", min(r for D,r in hist),
          "cores_below_target", sum(c for (D,r),c in hist.items() if r<path_min),
          "max_D",max(D for D,r in hist),
          "all_hit_annihilator_dimension", all(D+r==comb(m,2) for D,r in hist),
          "histogram_(D,r)",sorted(hist.items()),flush=True)
    paths.cache_clear()

for k in (3,4,5):
    for m in (k,k+1):
        census(k,m)
```
