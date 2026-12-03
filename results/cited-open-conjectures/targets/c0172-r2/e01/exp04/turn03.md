```python
from itertools import product
from collections import Counter
import networkx as nx

C = range(4)

def tile(kind, n):
    if kind == "T":
        return nx.complete_graph(3), [0,1,2]
    g = nx.cycle_graph(n)
    g.add_edges_from((i,n) for i in range(n))
    if kind == "W":
        return g, list(range(n))
    g.add_edges_from((i,n+1) for i in range(n))
    if kind == "O":
        return g, [0,1,n]
    if kind == "R":
        g.remove_edge(0,n-1)
        return g, [0,n,n-1,n+1]
    g.remove_edge(0,n)
    return g, [0,1,n,n-1]

def cases(m):
    return [(r,s) for r in range(m) for s in range(1<<m) if not (s>>r)&1]

def coverage(g, bd, x, ears):
    m = len(bd)
    es = list(zip(bd,bd[1:]+bd[:1]))
    strong = [x[a]!=x[b] and any(x[w] not in (x[a],x[b])
              for w in set(g[a])&set(g[b])) for a,b in es]
    masks = [sum(1<<c for c in {x[w] for w in g[v]}) for v in range(len(x))]
    ds = [len(g[v]) for v in range(len(x))]
    good = set()
    for s in range(1<<m):
        if any(s>>i&1 and ears[i]<0 for i in range(m)):
            continue
        ms, deg = masks[:], ds[:]
        for i,(a,b) in enumerate(es):
            if s>>i&1:
                ms[a] |= 1<<ears[i]
                ms[b] |= 1<<ears[i]
                deg[a] += 1
                deg[b] += 1
        if all(z.bit_count() >= min(3,d) for z,d in zip(ms,deg)):
            good.update((r,s) for r in range(m) if strong[r] and not (s>>r)&1)
    return good

def symmetries(g,bd):
    es = [frozenset(e) for e in zip(bd,bd[1:]+bd[:1])]
    perms = set()
    for f in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        mapped = [frozenset(f[v] for v in e) for e in es]
        if all(e in es for e in mapped):
            perms.add(tuple(es.index(e) for e in mapped))
    return sorted(perms)

def expand(raw, perms):
    return frozenset((p[r],sum(1<<p[j] for j in range(len(p)) if s>>j&1))
                     for r,s in raw for p in perms)

def canon(x):
    return x == tuple(dict.fromkeys(x).get(v) for v in ()) if not x else (
        list(dict.fromkeys(x)) == list(range(len(set(x)))))

def exceptional(kind,n):
    g,bd = tile(kind,n)
    m = len(bd)
    es = list(zip(bd,bd[1:]+bd[:1]))
    perms = symmetries(g,bd)
    target = set(cases(m))
    pool = {}
    for rest in product(C,repeat=len(g)-1):
        x=(0,)+rest
        if not canon(x):
            continue
        if any(len({x[w] for w in g[v]}) < min(3,len(g[v])) for v in g if v not in bd):
            continue
        opts = [tuple(c for c in C if c not in (x[a],x[b])) if x[a]!=x[b] else (-1,) for a,b in es]
        for ears in product(*opts):
            raw = coverage(g,bd,x,ears)
            if raw:
                key=expand(raw,perms)
                pool.setdefault(key,(x,ears,len(raw)))
                if key == target:
                    break
        if frozenset(target) in pool:
            break
    missing = target.copy()
    chosen = []
    while missing:
        row=max(pool,key=lambda k:len(k&missing))
        if not row&missing:
            break
        chosen.append((pool[row],len(row&missing)))
        missing-=row
    print(kind,n,"case count",len(target),"boundary edge symmetries",len(perms),
          "templates ((base colors, ear colors, raw coverage), new coverage with symmetries)",
          chosen,"missing",sorted(missing),flush=True)

for kind,n in [("T",0),("W",4),("O",4),("R",3),("S",3),("R",4),("S",4),("R",5),("S",5)]:
    exceptional(kind,n)

# Seek ONE coloring that handles every root and every subset for arbitrarily
# long rims. Fix pole colors to 0 and 1. Duplicate an internal nonpole-colored
# rim vertex: both copies see the two poles and the color of the other copy.
# Old neighbors see unchanged colors, and neither pole had degree below three.
for kind in ("R","S"):
    n=6
    g,bd=tile(kind,n)
    es=list(zip(bd,bd[1:]+bd[:1]))
    winners=Counter()
    witness=None
    for rim in product(C,repeat=n):
        x=rim+(0,1)
        copyable=[i for i in range(2,n-1) if rim[i]>=2]
        if not copyable or any(len({x[w] for w in g[v]})<3 for v in g):
            continue
        if not all(x[a]!=x[b] and any(x[w] not in (x[a],x[b])
                   for w in set(g[a])&set(g[b])) for a,b in es):
            continue
        winners[len(copyable)]+=1
        if witness is None:
            witness=x,copyable[0]
    print(kind,n,"universal labeled templates (poles fixed), by number of duplicable indices",
          dict(sorted(winners.items())),"first (colors,index)",witness,flush=True)
    assert witness is not None
    x,i=witness
    for copies in (0,1,2,7):
        y=x[:i]+(x[i],)*copies+x[i:]
        h,b=tile(kind,n+copies)
        ears=tuple(next(c for c in C if c not in (y[a],y[d]))
                   for a,d in zip(b,b[1:]+b[:1]))
        assert coverage(h,b,y,ears)==set(cases(len(b)))
```
