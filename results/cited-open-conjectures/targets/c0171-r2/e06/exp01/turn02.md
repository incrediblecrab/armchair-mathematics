```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as sp

# Length 3 also reduces to length 1: the first trim saves 1/2,
# and the second saves at least 1/2. Test the remaining length 2,
# allowing a short leaf even at the long arm's attachment site.
Q = 10**22

@lru_cache(None)
def bounds(p):
    a = isqrt(Q*Q // p)
    return a, a + (a*a*p != Q*Q)

def sub(a, b):
    c = a.copy()
    c.subtract(b)
    return c

def expr(c):
    return sp.simplify(sum(k/sp.sqrt(p) for p,k in c.items() if k))

def sign(c):
    lo = hi = 0
    for p,k in c.items():
        a,b = bounds(p)
        lo += k*(a if k >= 0 else b)
        hi += k*(b if k >= 0 else a)
    if lo > 0: return 1
    if hi < 0: return -1
    if lo == hi == 0: return 0
    s = sp.sign(expr(c))
    assert s in (-1,0,1)
    return int(s)

def R(G):
    return Counter(G.degree(u)*G.degree(v) for u,v in G.edges())

def paircounts(G):
    return sorted(Counter(tuple(sorted((G.degree(u),G.degree(v))))
                          for u,v in G.edges()).items())

atlas = [G for G in nx.graph_atlas_g() if len(G) >= 2 and nx.is_connected(G)]
cores = [G for G in atlas if not list(nx.bridges(G))]

# Every connected order-8 graph has a vertex with connected deletion
# (take a spanning-tree leaf). In a bridgeless core its degree is >=2.
# The signature only buckets representatives; isomorphism decides equality.
buckets = defaultdict(list)
for A in atlas:
    if len(A) != 7: continue
    for mask in range(1,128):
        if mask.bit_count() < 2: continue
        if any(A.degree(v) == 1 and not (mask >> v & 1) for v in A): continue
        B = A.copy()
        B.add_edges_from((7,v) for v in A if mask >> v & 1)
        deg = dict(B.degree())
        sig = tuple(sorted((deg[v], tuple(sorted(deg[u] for u in B[v]))) for v in B))
        bucket = buckets[sig]
        if not any(nx.is_isomorphic(B,H) for H in bucket):
            bucket.append(B)
for bucket in buckets.values():
    cores.extend(B for B in bucket if not list(nx.bridges(B)))
print("Distinct bridgeless cores by order:", sorted(Counter(map(len,cores)).items()), flush=True)

stats = Counter()
mins = {}
witness = {}
def record(key,gap,B,x,marks,G):
    if key not in mins or sign(sub(gap,mins[key])) < 0:
        mins[key] = gap
        witness[key] = (sorted(B.edges()), x, marks, paircounts(G),
                        sorted(nx.eccentricity(G).items()))

for B in cores:
    n = len(B)
    ds = dict(nx.all_pairs_shortest_path_length(B))
    eb = [max(ds[v].values()) for v in range(n)]
    for x in [None, *range(n)]:
        typ = "short only" if x is None else "length-two root"
        if x is None:
            F = B
            ef = eb
        else:
            F = B.copy()
            nx.add_path(F,[x,n,n+1])
            ef = [max(eb[v],ds[v][x]+2) for v in range(n)]
        # A noncore vertex cannot beat its attachment site: for the
        # inner long-arm vertex use ecc_F(x) = max(2,ecc_B(x)).
        r = min(ef)
        base = sub(R(F),Counter({1:r}))
        stats[typ,"bases"] += 1
        if sign(sub(base,Counter({1:1}))) >= 0:
            continue
        stats[typ,"below unit gap"] += 1
        assert nx.radius(F) == r
        s = sign(base)
        stats[typ,"bare violations"] += s < 0
        if x is not None or s < 0:
            record(typ+" unmarked",base,B,x,[],F)

        # Adding short leaves increases R strictly. If the radius rises,
        # each old center in B needs a marked core site at distance r.
        # Conversely these constraints suffice, since no arm vertex can
        # beat its core attachment even after the marking.
        far = [sum(1 << u for u in B if ds[v][u] == r)
               for v in B if ef[v] == r]
        if 0 in far: continue
        for mask in range(1,1 << n):
            if not all(mask & f for f in far): continue
            stats[typ,"hitting masks"] += 1
            # A minimal hitting set has a private constraint for each bit.
            private = 0
            for f in far:
                z = f & mask
                if z & (z-1) == 0: private |= z
            if private != mask: continue
            stats[typ,"minimal hitting masks"] += 1
            marks = [u for u in B if mask >> u & 1]
            G = F.copy()
            G.add_edges_from((v,len(F)+i) for i,v in enumerate(marks))
            assert nx.radius(G) == r+1
            gap = sub(R(G),Counter({1:r+1}))
            s = sign(gap)
            stats[typ,"marked violations"] += s < 0
            stats[typ,"marked equalities"] += s == 0
            record(typ+" marked",gap,B,x,marks,G)

for typ in ["short only","length-two root"]:
    print(typ, {k:v for (t,k),v in sorted(stats.items()) if t==typ})
for key in sorted(mins):
    print(key,"least tested gap:",expr(mins[key]))
    print("core edges, length-two root, short marks, degree pairs, eccentricities:",
          witness[key])
```
