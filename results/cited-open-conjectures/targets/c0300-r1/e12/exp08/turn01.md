```python
from itertools import combinations, product
from collections import Counter
from threading import Timer
import networkx as nx
from pysat.solvers import Glucose4

def path(*v):
    return list(zip(v, v[1:]))

def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]

# P is the logged 11-vertex patch, not the pentagon to which it was matched.
P = cycle(5) + path(4,5,6,0) + path(6,7,8,1) + path(8,9,10,2)
ports = (3,5,7,9,10)
B = list(product((0,1), (2,3))) + path(0,4,5,1) + path(2,6,7,3)
B12 = B + path(4,8,9,10,11,5)
C16 = cycle(16) + [(2,14),(3,12),(5,11),(7,10),(8,15),(9,13)]
align = [(a,d) for d in (1,-1) for a in range(5)]

def poleport(ad,i):
    a,d = ad
    return ports[(a+d*i) % 5]

def spec(kind):
    if kind == "B":
        dirs = [tuple(8+(j+s)%4 for j in range(4)) for s in (0,1,0,1,0)]
        return 12, B12, dirs
    return 16, C16, [(1,4,6,0)]*5  # N,E,S,W

def graph(kind, north, south):
    k, edges, dirs = spec(kind)
    g = nx.Graph()
    for i in range(5):
        g.add_edges_from((k*i+x,k*i+y) for x,y in edges)
        j = (i+1)%5
        g.add_edge(k*i+dirs[i][1], k*j+dirs[j][3])
    start = 5*k
    for side, ads in [(0,north),(2,south)]:
        for ad in ads:
            g.add_edges_from((start+x,start+y) for x,y in P)
            for i in range(5):
                g.add_edge(k*i+dirs[i][side], start+poleport(ad,i))
            start += 11
    return g

def eight(kind, north, south, seconds):
    g = graph(kind,north,south)
    k,_,_ = spec(kind)
    def x(v,c):
        return 8*v+c+1
    with Glucose4() as sat:
        for v in range(len(g)):
            row = [x(v,c) for c in range(8)]
            for q in combinations(row,6):
                sat.add_clause(q)
            for q in combinations(row,4):
                sat.add_clause([-z for z in q])
        for u,v in g.edges():
            for c in range(8):
                sat.add_clause([-x(u,c),-x(v,c)])
        if kind == "B":
            for i in range(5):
                for c in range(8):
                    for q in combinations(range(8),6):
                        sat.add_clause([x(k*i+v,c) for v in q])
        u,v = (0,2) if kind == "B" else (0,1)
        for j in range(3):
            sat.add_clause([x(u,j)])
            sat.add_clause([x(v,3+j)])
        timer = Timer(seconds,sat.interrupt)
        timer.start()
        try:
            ok = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ok is not True:
            return ("timeout" if ok is None else "no eight-row solution"), None
        model = set(sat.get_model())
    m = [sum(1<<c for c in range(8) if x(v,c) in model) for v in range(len(g))]
    assert all(z.bit_count()==3 for z in m)
    assert all((m[u]&m[v])==0 for u,v in g.edges())
    if kind == "B":
        assert all(sum((m[k*i+v]>>c)&1 for v in range(8))==3
                   for i in range(5) for c in range(8))
    return "exact certificate", m

def show(kind, north, south, m):
    k,_,_ = spec(kind)
    enc = lambda a: bytes(a).hex()
    print("equator", [enc(m[k*i:k*(i+1)]) for i in range(5)])
    off = 5*k
    for side,ads in [("N",north),("S",south)]:
        print(side, [(ad,enc(m[off+11*j:off+11*(j+1)])) for j,ad in enumerate(ads)])
        off += 11*len(ads)

def independent(n,edges):
    adj = [0]*n
    for u,v in edges:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    rows = [0]
    for v in range(n):
        rows += [s | (1<<v) for s in rows if not s & adj[v]]
    return rows

def project(s, vertices):
    return sum(((s>>v)&1)<<i for i,v in enumerate(vertices))

def transfer(kind, core_only):
    k,edges,dirs = spec(kind)
    rows = independent(k,edges)
    pole_rows = independent(11,P)
    neg = -10**6
    tables = []
    for dr in dirs:
        t = {}
        for n,s,h,e in product(range(2),repeat=4):
            forbidden = (n<<dr[0]) | (s<<dr[2]) | (h<<dr[3])
            t[n,s,h,e] = max((((r & 255) if core_only else r).bit_count()
                              for r in rows if not r & forbidden and ((r>>dr[1])&1)==e),
                              default=neg)
        tables.append(t)
    ring = {}
    for a,b in product(range(32),repeat=2):
        best = neg
        for first in range(2):
            dp = [0 if h==first else neg for h in range(2)]
            for i,t in enumerate(tables):
                n,s = (a>>i)&1, (b>>i)&1
                dp = [max(dp[h]+t[n,s,h,e] for h in range(2)) for e in range(2)]
            best = max(best,dp[first])
        ring[a,b] = best
    caps = {}
    for ad in align:
        vals = {}
        vs = [poleport(ad,i) for i in range(5)]
        for r in pole_rows:
            m = project(r,vs)
            vals[m] = max(vals.get(m,neg), 0 if core_only else r.bit_count())
        caps[ad] = vals
    return Counter(max(wa+wb+ring[a,b] for a,wa in caps[na].items()
                       for b,wb in caps[sa].items()) for na,sa in product(align,repeat=2))

for kind in ("B","C16"):
    # Simultaneous test: one equator, ten separately extendible copies of each
    # pole. Only individual two-pole subgraphs need to be planar or subcubic.
    status,m = eight(kind,align,align,35)
    print(kind,"all 100 alignments",status,flush=True)
    if m is not None:
        show(kind,align,align,m)
    else:
        status,m = eight(kind,align[:1],align[:1],15)
        print(kind,"identity alignment",status)
        if m is not None:
            show(kind,align[:1],align[:1],m)
    elig = Counter()
    for a,b in product(align,repeat=2):
        g = graph(kind,[a],[b])
        elig[(len(g),g.number_of_edges(),max(dict(g.degree()).values()),
              sum(nx.triangles(g).values())//3,nx.check_planarity(g)[0])] += 1
    print(kind,"(n,edges,Delta,triangles,planar):",dict(elig))
    if kind == "B":
        print("W=40, unrestricted A histogram:",dict(transfer(kind,True)))
    print(kind,"unrestricted alpha histogram:",dict(transfer(kind,False)),flush=True)
```
