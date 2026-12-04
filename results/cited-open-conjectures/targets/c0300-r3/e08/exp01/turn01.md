```python
import base64, itertools as it, json, time, zlib
from collections import Counter, defaultdict, deque
from functools import lru_cache
import networkx as nx

start = time.monotonic()
target = {8: 1, 16: 6, 24: 16, 32: 84}
catalog = {}
sources = {}
pair = it.combinations

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def adjacency(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def graph(a):
    G = nx.empty_graph(len(a))
    G.add_edges_from((u,v) for u, row in enumerate(a) for v in bits(row >> (u+1) << (u+1)))
    return G

def change(a, removed=(), added=()):
    b = list(a)
    for u,v in (*removed, *added):
        b[u] ^= 1 << v
        b[v] ^= 1 << u
    return tuple(b)

def alpha(a, mask=None):
    @lru_cache(None)
    def f(s):
        if not s:
            return 0
        v = min(bits(s), key=lambda x: (s & a[x]).bit_count())
        N = s & a[v]
        t = s ^ (1 << v)
        take = 1 + f(t & ~N)
        if N.bit_count() <= 1:
            return take
        if N.bit_count() == 2:
            x,y = bits(N)
            if a[x] >> y & 1:
                return take
            return max(take, 2 + f(t & ~(N | a[x] | a[y])))
        return max(take, f(t))
    return f((1 << len(a)) - 1 if mask is None else mask)

def encode(G):
    return nx.to_graph6_bytes(G, header=False).strip().decode()

def snapshot():
    data = {n: [encode(g) for g in gs] for n,gs in catalog.items()}
    return base64.b85encode(zlib.compress(json.dumps(data).encode(), 9)).decode()

for n in target:
    k = n//8
    gs = catalog[n] = []
    bins = defaultdict(list)
    why = sources[n] = Counter()
    q = deque()
    expanded = set()
    seen_valid = set()
    allv = (1 << n)-1

    def insert(a, source, tight=False, planar=False):
        if a in seen_valid:
            return
        if any(not 2 <= x.bit_count() <= 3 for x in a):
            return
        if any(a[u] & a[v] for u in range(n) for v in bits(a[u]) if u<v):
            return
        if not tight and alpha(a) != 3*k:
            return
        G = graph(a)
        if not nx.is_connected(G) or (not planar and not nx.check_planarity(G)[0]):
            return
        seen_valid.add(a)
        key = (G.number_of_edges(), nx.weisfeiler_lehman_graph_hash(G, iterations=5))
        if any(nx.is_isomorphic(G, H) for H in bins[key]):
            return
        bins[key].append(G)
        gs.append(G)
        q.append((a,G))
        why[source] += 1

    m = n//2
    P = nx.empty_graph(n)
    for i in range(m):
        P.add_edges_from([(i,(i+1)%m), (i,m+i), (m+i,m+(i+2)%m)])
    insert(adjacency(P), "Petersen")
    if n == 16:
        insert(adjacency(nx.from_graph6_bytes(b'OqMB?KO?G@?A?B?@?AO?B')), "given")
    if n == 24:
        insert(adjacency(nx.from_graph6_bytes(b'W`GO[@_?Y??@CA?@??[?G??CGO?A?O??KC?_?_?O?AO???F')), "given")
    for h in range(8, n//2+1, 8):
        for i,A in enumerate(catalog[h]):
            for j,B in enumerate(catalog[n-h]):
                if h == n-h and j < i:
                    continue
                a = adjacency(nx.disjoint_union(A,B))
                for u,v in it.product([u for u in A if A.degree(u)==2],
                                      [h+v for v in B if B.degree(v)==2]):
                    insert(change(a, added=[(u,v)]), "bridge", True, True)

    def easy_closure():
        while q and (len(gs)<target[n] or n==8):
            a,G = q.popleft()
            ports = [u for u in G if a[u].bit_count()==2]
            for u,v in pair(ports,2):
                if not ((a[u] >> v & 1) or (a[u] & a[v])):
                    # An edge cannot increase alpha. Check tightness independently below.
                    insert(change(a,added=[(u,v)]), "add")
            for u,v in G.edges:
                if min(G.degree(u),G.degree(v))==3:
                    insert(change(a,removed=[(u,v)]), "delete", planar=True)

    easy_closure()
    i = 0
    while i < len(gs) and len(gs)<target[n] and time.monotonic()-start<225:
        G = gs[i]
        i += 1
        a = adjacency(G)
        edges = list(G.edges)
        for v in G:
            if G.degree(v)!=2:
                continue
            x,y = G[v]
            for s,t in edges:
                if v not in (s,t):
                    insert(change(a,[(x,v),(v,y),(s,t)],[(x,y),(s,v),(v,t)]), "move subdivision")
        for (u,v),(s,t) in pair(edges,2):
            if len({u,v,s,t})!=4:
                continue
            for x,y in [(s,t),(t,s)]:
                if (a[u] >> x | a[v] >> y) & 1:
                    continue
                b = change(a, [(u,v),(s,t)], [(u,x),(v,y)])
                if b[u]&b[x] or b[v]&b[y]:
                    continue
                # A too-large set must contain a pair whose edge was removed.
                if any(2 + alpha(b, allv & ~(b[l]|b[r]|(1<<l)|(1<<r))) > 3*k
                       for l,r in [(u,v),(s,t)]):
                    continue
                insert(b, "2-switch", tight=True)
        easy_closure()
    for G in gs:
        assert alpha(adjacency(G)) == 3*k
    print("order", n, "found", len(gs), "expected", target[n],
          "by edges", sorted(Counter(G.number_of_edges() for G in gs).items()),
          "by construction", dict(why), "seconds", round(time.monotonic()-start,1), flush=True)

print("CATALOG", snapshot(), flush=True)
```
