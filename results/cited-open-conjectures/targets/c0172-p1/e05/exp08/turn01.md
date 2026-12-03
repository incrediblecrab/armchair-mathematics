```python
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict
from pysat.solvers import Solver
import networkx as nx

C = range(4)
def bits(xs):
    return sum(1 << x for x in set(xs))

# Local vertex order starts P,Q,a,b,c,d. No edge PQ.
def sector(filled):
    g = nx.Graph()
    g.add_nodes_from(range(6))
    def new():
        j = len(g)
        g.add_node(j)
        return j
    g.add_edges_from(product((0, 1), (2, 3, 4, 5)))
    g.add_edges_from([(2, 3), (4, 5)])
    if not filled:
        g.add_edge(3, 4)
        return g
    f = dict(zip((0, 2, 8, 3), (0, 3, 1, 4)))
    for j in (1, 4, 5, 6, 7):
        f[j] = new()
    for face in ("016","024","046","146","248","357","358","578"):
        nx.add_cycle(g, [f[int(j)] for j in face])
    # Canonical F: even/even, length 2, all path triangles guarded.
    for face in ("0173", "1487"):
        u,x,v,y = (f[int(j)] for j in face)
        z = new()
        for pole in (u,v):
            for s,t in ((x,z),(z,y)):
                nx.add_cycle(g, (pole,s,t))
                guard = new()
                g.add_edges_from((guard,k) for k in (pole,s,t))
    return g

graphs = [sector(False), sector(True)]
def tabulate(g):
    # Normalize P,Q=0,1. Project onto d and the actual sector
    # neighbor-color masks of P,Q,d. Only these three stars are deferred.
    def var(v,k): return 4*v+k+1
    n = len(g)
    cnf = []
    for v in g:
        cnf.append([var(v,k) for k in C])
        cnf.extend([ -var(v,j), -var(v,k)] for j,k in combinations(C,2))
        if v not in (0,1,5):
            for bad in combinations(C,min(g.degree(v),3)-1):
                cnf.append([var(w,k) for w in g[v] for k in C if k not in bad])
    cnf.extend(([var(0,0)], [var(1,1)]))
    aux = list(range(4*n+1,4*n+13))
    for j,v in enumerate((0,1,5)):
        for k in C:
            t = aux[4*j+k]
            neigh = [var(w,k) for w in g[v]]
            cnf.append([-t]+neigh)
            cnf.extend([-u,t] for u in neigh)
    table = {}
    with Solver(name="g3",bootstrap_with=cnf) as s:
        while s.solve():
            model = set(s.get_model())
            cols = tuple(next(k for k in C if var(v,k) in model) for v in range(n))
            masks = tuple(bits(cols[w] for w in g[v]) for v in (0,1,5))
            assert all(m.bit_count() >= min(3,g.degree(v))
                       for v in g if v not in (0,1,5)
                       for m in [bits(cols[w] for w in g[v])])
            key = (cols[5],*masks)
            assert key not in table
            table[key] = cols
            s.add_clause([-var(5,cols[5])] + [-t if t in model else t for t in aux])
    return table

tables = [tabulate(g) for g in graphs]
for t,T in enumerate(tables):
    print(("plain","F")[t], "exact projected signatures by d:",
          [sum(k[0]==d for k in T) for d in C], flush=True)

# A second, sufficient-only F table tests whether the ring can close
# even without relying on *any* interior F neighbor at a pole:
# b,c outside {P,Q}, a the other color from b, d outside {P,Q}.
# Normalize c=2; P and Q then both get at least {2,3} from a,b.
robust = {(d,12,12,7):None for d in (2,3)}
alltables = tables + [robust]

@lru_cache(None)
def options(t,p,q,d,capmask):
    perm = (p,q,*sorted(set(C)-{p,q}))
    def relabel(m): return bits(perm[k] for k in C if m>>k&1)
    pairs = {}
    for (e,l,r,n),col in alltables[t].items():
        if perm[e] != d or (relabel(n)|capmask).bit_count()<3: continue
        L,R = relabel(l),relabel(r)
        if (L,R) not in pairs:
            pairs[L,R] = None if col is None else tuple(perm[k] for k in col)
    # Dominance is used only for existence, after the exact projection.
    return tuple((l,r,col) for (l,r),col in pairs.items()
                 if not any((l,r)!=(x,y) and l&x==l and r&y==r for x,y in pairs))

def join(p,d,h,kind):
    rows = [options(kind if i in (0,2) else 0, p[i],p[(i+1)%5],d[i],
                    bits((h,d[i-1],d[(i+1)%5]))) for i in range(5)]
    @lru_cache(None)
    def walk(i,r,first):
        if i==5: return () if (r|first).bit_count()>=3 else None
        for L,R,col in rows[i]:
            if (r|L).bit_count()<3: continue
            tail = walk(i+1,R,first)
            if tail is not None: return (col,)+tail
        return None
    for L,R,col in rows[0]:
        tail = walk(1,R,L)
        if tail is not None: return (col,)+tail
    return None

def rebuild(p,d,h,local):
    G = nx.Graph()
    col = {("p",i):p[i] for i in range(5)}
    col["h"] = h
    for i,word in enumerate(local):
        g = graphs[int(i in (0,2))]
        lab = lambda v: ("p",i) if v==0 else ("p",(i+1)%5) if v==1 else (i,v)
        for v in g:
            assert col.setdefault(lab(v),word[v]) == word[v]
        G.add_edges_from((lab(v),lab(w)) for v,w in g.edges)
        assert word[5]==d[i]
        G.add_edges_from([((i,5),((i+1)%5,5)),("h",(i,5))])
    stars = {v:bits(col[w] for w in G[v]) for v in G}
    assert all(m.bit_count()>=min(3,G.degree(v)) for v,m in stars.items())
    return G,col,stars

def canon(w):
    used = list(dict.fromkeys(w))
    return tuple(used.index(k) for k in w)
words = [p for p in product(C,repeat=5) if canon(p)==p and all(p[i]!=p[i-1] for i in range(5))]
caps = [(d,h) for h in C for d in product(C,repeat=5)
        if len(set(d))>=3 and all(len({h,d[i],d[i-1]})==3 for i in range(5))]
assert len(words)==10 and len(caps)==120
digits = lambda w: "".join(map(str,w))
print("word | repeated-distance-two centers:actual neighbor colors | "
      "feasible labeled rainbow caps (exact F, sufficient F); also rainbow on shoulders")
for iw,p in enumerate(words):
    counts = [0]*4
    first = None
    for d,h in caps:
        shoulder = all(len({p[i],d[i-1],d[i]})==3 for i in range(5))
        for kind in (1,2):
            local = join(p,d,h,kind)
            if local is None: continue
            counts[kind-1] += 1
            counts[kind+1] += int(shoulder)
            if kind==1 and first is None:
                G,col,stars = rebuild(p,d,h,local)
                first = [(i,digits(k for k in C if stars["p",i]>>k&1))
                         for i in range(5) if p[i-1]==p[(i+1)%5]]
                if iw==0:
                    outer = [v for i in range(5) for v in (("p",i),(i,2))]
                    H = G.copy()
                    H.add_edges_from(("exterior",v) for v in outer)
                    assert nx.check_planarity(H)[0] and H.number_of_edges()==3*len(H)-6
                    for mask in range(32):
                        J = G.copy()
                        cc = col.copy()
                        for i in range(5):
                            if mask>>i&1:
                                tri = ("h",(i,5),((i+1)%5,5))
                                cc["guard",i], = set(C)-{cc[v] for v in tri}
                                J.add_edges_from((("guard",i),v) for v in tri)
                        assert all(len({cc[w] for w in J[v]})>=min(3,J.degree(v)) for v in J)
                    print("witness n,m",len(G),G.number_of_edges(),"h,d",h,digits(d),
                          "sector words",*[digits(x) for x in local],
                          "star histogram", {k:sum(m.bit_count()==k for m in stars.values()) for k in (3,4)})
    print(digits(p),first,counts,flush=True)
```
