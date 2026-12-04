```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, gcd, prod
import networkx as nx

def pairs(S):
    return combinations(S, 2)

def edge(a, b):
    return (a, b) if a < b else (b, a)

@lru_cache(None)
def path_orders(k, forbidden):
    return tuple(p for p in permutations(range(k)) if p[0] < p[-1] and
                 all(edge(a,b) not in forbidden for a,b in zip(p,p[1:])))

def orders(k, live):
    support = sorted({v for e in live for v in e})
    if len(support) > k:
        return support, ()
    ix = {v:i for i,v in enumerate(support)}
    forbidden = frozenset((ix[a],ix[b]) for a,b in live)
    return support, path_orders(k, forbidden)

def fits(k, live):
    return bool(orders(k,live)[1])

def primitive(v):
    g = 0
    for x in v:
        g = gcd(g,x)
    if not g:
        return tuple(v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)

def add(B, v):
    for i,w in sorted(B.items()):
        if v[i]:
            a,b = w[i],v[i]
            v = primitive([a*x-b*y for x,y in zip(v,w)])
    i = next((i for i,x in enumerate(v) if x),None)
    if i is not None:
        B[i] = primitive(v)

def census(s,k,m):
    n = s+m
    V = tuple(range(n))
    outsider_sets = list(combinations(V,m-k))
    assert m-k in (0,1)

    # In one repaired copy, remove outsiders O. The original live graph
    # F-O has at most k+2 nonisolates and at most C(k-1,2)+1 edges.
    # Enumerate its nonisolated core via the complete graph atlas (k+2 <= 7).
    # If |O|=1, the outsider may have ANY neighborhood on the padded core.
    anchors = []
    for A in nx.graph_atlas_g():
        if not A or min(dict(A.degree()).values()) == 0 or len(A)>k+2:
            continue
        E = frozenset(edge(a,b) for a,b in A.edges)
        if len(E)>comb(k-1,2)+1 or fits(k,E):
            continue
        if any(fits(k,E-{e}) for e in E):
            anchors.append((len(A),E))

    def inputs():
        for h,E in anchors:
            if m==k:
                yield E
            else:
                x = n-1
                for d in range(m):  # repaired (s+2)-clique implies Delta(F)<=m-1
                    for N in combinations(range(x),d):
                        yield E | frozenset((a,x) for a in N)

    def repairs(E):
        by_mark = defaultdict(list)
        for O in outsider_sets:
            live = frozenset(e for e in E if not set(O).intersection(e))
            if fits(k,live):
                return None
            for mark in live:
                support, ps = orders(k, live-{mark})
                if ps:
                    by_mark[mark].append((O,support,ps))
        return by_mark if len(by_mark)==len(E) else None

    coords = tuple(pairs(range(m)))
    @lru_cache(None)
    def val(T,e):
        a,b = e
        return (b-a)*prod((a-z)*(b-z) for z in T)
    @lru_cache(None)
    def R(T):
        return tuple(val(T,e) for e in coords)

    def allrank(E,by_mark):
        B = {}
        target = comb(m,2)-len(E)  # proven upper bound on rank for true repairs
        checked, seen_rows = set(), set()
        for mark in sorted(E):
            for O,support,ps in by_mark[mark]:
                options = sorted(set(V)-set(O)-set(support))
                for pad in combinations(options,k-len(support)):
                    labels = support+list(pad)
                    A = set(O)|set(labels)
                    for perm in ps:
                        p = [labels[i] for i in perm]
                        ts = [tuple(sorted(A-{a,b})) for a,b in zip(p,p[1:])]
                        key = (mark,tuple(sorted(ts)))
                        if key in checked:
                            continue
                        checked.add(key)
                        z = [val(T,mark) for T in ts]
                        i = next(i for i,v in enumerate(z) if v)
                        assert all(val(T,e)==0 for T in ts for e in E if e!=mark)
                        for j,T in enumerate(ts):
                            if j==i:
                                continue
                            w = R(T) if z[j]==0 else tuple(z[i]*a-z[j]*b for a,b in zip(R(T),R(ts[i])))
                            w = primitive(w)
                            if w not in seen_rows:
                                add(B,w)
                                seen_rows.add(w)
                        if len(B)==target:
                            return target
        assert len(B)<=target
        return len(B)

    path_min = min(A.number_of_edges() for A in nx.graph_atlas_g() if len(A)==m
                   and (lambda E: not fits(k,E) and all(fits(k,E-{e}) for e in E))(
                       frozenset(edge(a,b) for a,b in nx.non_edges(A))))
    # fits(k,E) on m vertices with no outsiders only represents P_k when m=k.
    # For m>k use direct path enumeration, ignoring m-k unused vertices.
    if m!=k:
        def pathsat(A):
            E = set(edge(a,b) for a,b in A.edges)
            misses = set(pairs(range(m)))-E
            repaired = set()
            for p in permutations(range(m),k):
                if p[0]>p[-1]:
                    continue
                need = {edge(a,b) for a,b in zip(p,p[1:])}-E
                if not need:
                    return False
                if len(need)==1:
                    repaired.update(need)
            return misses==repaired
        path_min = min(A.number_of_edges() for A in nx.graph_atlas_g() if len(A)==m and pathsat(A))

    classes = defaultdict(list)
    hist = Counter()
    low = {}
    extremal = []
    for E in inputs():
        ds = Counter(v for e in E for v in e)
        if max(ds.values()) >= m:
            continue
        data = repairs(E)
        if data is None:
            continue
        key = tuple(sorted(ds.values()))
        A = nx.Graph()
        A.add_nodes_from(V)
        A.add_edges_from(E)
        if any(nx.is_isomorphic(A,B) for B in classes[key]):
            continue
        classes[key].append(A)
        r = allrank(E,data)
        hist[len(E),r] += 1
        if r < path_min:
            low.setdefault((len(E),r),(sorted(E),n-len(ds)))
        if len(E) >= comb(m,2)-path_min:
            extremal.append((len(E),r,n-len(ds)))
    print("s,k,m", (s,k,m),"anchor types",len(anchors),"saturated types",sum(hist.values()),
          "sat(m,Pk)",path_min,"(D,r):counts",sorted(hist.items()),flush=True)
    print("low rank representatives (edges F, #isolates)",low,flush=True)
    print("at/above conjectured D: (D,r,#isolates)",sorted(extremal),flush=True)

for k,m in [(4,4),(4,5),(5,5),(5,6)]:
    census(4,k,m)
```
