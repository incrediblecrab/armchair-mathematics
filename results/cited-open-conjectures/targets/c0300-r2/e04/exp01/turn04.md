```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = monotonic()

def faces(R):
    step = [3*u + (R[u].index(v)+1)%3 for v,row in enumerate(R) for u in row]
    used = bytearray(len(step))
    out = []
    for d in range(len(step)):
        if not used[d]:
            f = []
            while not used[d]:
                used[d] = 1
                f.append(d)
                d = step[d]
            out.append(f)
    return out

# Canonical BFS code of a cubic rotation system, up to simultaneous reflection.
def code(R):
    n = len(R)
    walks = faces(R)
    if len(walks) != 2+n//2:
        return None
    size = [0]*(3*n)
    for f in walks:
        for d in f:
            size[d] = len(f)
    typ = [tuple(sorted(size[3*v:3*v+3])) for v in range(n)]
    counts = Counter(typ)
    root_type = min(counts, key=lambda a: (counts[a],a))
    flags = [(tuple(typ[R[v][(i+h*sgn)%3]] for h in range(3)),v,i,sgn)
             for v in range(n) if typ[v] == root_type
             for i in range(3) for sgn in (1,-1)]
    least = min(flags)[0]
    best = None
    for key,v,i,sgn in flags:
        if key != least:
            continue
        lab = [-1]*n
        lab[v] = 0
        q = [(v,i)]
        b = bytearray()
        for x,j in q:
            row = R[x]
            for y in (row[j],row[(j+sgn)%3],row[(j-sgn)%3]):
                if lab[y] < 0:
                    lab[y] = len(q)
                    q.append((y,R[y].index(x)))
                b.append(lab[y])
        assert len(b) == 3*n
        if best is None or b < best:
            best = bytes(b)
    return best

def decode(b):
    return tuple(tuple(b[i:i+3]) for i in range(0,len(b),3))

def augment(R, e, f):
    u,v = e
    x,y = f
    a = len(R)
    rows = list(R)
    for p,r,z in [(u,v,a),(v,u,a),(x,y,a+1),(y,x,a+1)]:
        rows[p] = tuple(z if j == r else j for j in rows[p])
    return tuple(rows)+((u,a+1,v),(x,a,y))

def irreducibles(n):
    def diamond(G,a):
        G.add_edges_from([(a,a+2),(a,a+3),(a+1,a+2),(a+1,a+3),(a+2,a+3)])
    if n%4 == 0:
        G = nx.Graph()
        for a in range(0,n,4):
            diamond(G,a)
            G.add_edge(a+1,(a+4)%n)
        yield G
    # Without a reducible edge, triangles are diamonds, and the vertices
    # outside diamonds are independent. Contracting nonempty diamond chains
    # gives a cubic multigraph with q vertices and n >= q+4*(3q/2).
    # Through order 16 the only nonempty skeleton has two vertices.
    if n == 14:
        for skel in [[(0,1)]*3,[(0,0),(0,1),(1,1)]]:
            G = nx.Graph()
            for h,(x,y) in enumerate(skel):
                a = 2+4*h
                diamond(G,a)
                G.add_edges_from([(x,a),(y,a+1)])
            yield G

maps = {}
def generate(n):
    out = set()
    for G in irreducibles(n):
        rows = [tuple(sorted(G[v])) for v in range(n)]
        for bits in range(0,1<<n,2):
            R = tuple(row[::-1] if bits>>i&1 else row for i,row in enumerate(rows))
            c = code(R)
            if c is not None:
                out.add(c)
    # Smoothing a nonbridge joining two triangle-free vertices, or an edge
    # of an isolated triangle, gives a smaller simple connected plane map.
    for R in maps.get(n-2,[]):
        for f in faces(R):
            darts = [(d//3,R[d//3][d%3]) for d in f]
            for e,h in combinations(darts,2):
                if e == h[::-1]:
                    continue
                c = code(augment(R,e,h))
                assert c is not None
                out.add(c)
    # Smoothing a bridge with two triangle-free endpoints yields two simple
    # connected maps. Restore both possible relative embedding orientations.
    for k in range(4,(n-2)//2+1,2):
        j = n-2-k
        for A in maps[k]:
            for B in maps[j]:
                for sign in (1,-1):
                    R = A+tuple(tuple(k+x for x in row[::sign]) for row in B)
                    for u in range(k):
                        for v in R[u]:
                            for x in range(k,k+j):
                                for y in R[x]:
                                    c = code(augment(R,(u,v),(x,y)))
                                    assert c is not None
                                    out.add(c)
    return list(map(decode,sorted(out)))

def edge(x,y):
    return (min(x,y),max(x,y))

def dihedral(f):
    return min(g[i:]+g[:i] for g in (f,f[::-1]) for i in range(len(f)))

def patches(G,R):
    n = len(R)
    tri = [{edge(i,j),edge(i,k),edge(j,k)} for i,j,k in combinations(range(n),3)
           if G.has_edge(i,j) and G.has_edge(j,k) and G.has_edge(i,k)]
    aut = None
    seen_faces, seen_orders = set(),set()
    for walk in faces(R):
        f = tuple(d//3 for d in walk)
        arcs = tuple(zip(f,f[1:]+f[:1]))
        es = sorted({edge(*e) for e in arcs})
        if any(t.isdisjoint(es) for t in tri):
            continue
        if aut is None:
            aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        images = [dihedral(tuple(a[v] for v in f)) for a in aut]
        fk = min(images)
        if fk in seen_faces:
            continue
        seen_faces.add(fk)
        perms = {tuple(es.index(edge(a[x],a[y])) for x,y in es)
                 for a,image in zip(aut,images) if image == dihedral(f)}
        for ix in combinations_with_replacement(range(len(es)),5):
            if any(tuple(sorted(g[i] for i in ix)) < ix for g in perms):
                continue
            k = Counter(es[i] for i in ix)
            if any(t.isdisjoint(k) for t in tri):
                continue
            pos = [(x,y,j) for (x,y),m in k.items() for j in range(m)]
            sides = [[i for i,arc in enumerate(arcs) if edge(*arc)==(x,y)]
                     for x,y,j in pos]
            for side in product(*sides):
                order = tuple(z for i,z in sorted(zip(side,pos),key=lambda p:
                    (p[0],p[1][2] if arcs[p[0]][0]==p[1][0] else -p[1][2])))
                key = min(dihedral(tuple((*edge(a[x],a[y]),j if a[x]<a[y] else k[x,y]-1-j)
                                         for x,y,j in order)) for a in aut)
                if key in seen_orders:
                    continue
                seen_orders.add(key)
                H = G.copy()
                for (x,y),m in k.items():
                    H.remove_edge(x,y)
                    nx.add_path(H,[x,*(n+order.index((x,y,j)) for j in range(m)),y])
                yield H

pairs = [(1<<i)|(1<<((i+2)%5)) for i in range(5)]
pent = [0]+[1<<i for i in range(5)]+pairs
cost = [2-max(r.bit_count() for r in pent if not r&p) for p in range(32)]
rings = [tuple(pairs[(i+j)%5] for i,m in enumerate(mult) for _ in range(m))
         + ((1<<j,) if single else ())
         for single,mult in [(False,[2,1,1,2,2]),(True,[1,2,2,1,1])] for j in range(5)]

def tickets(H,n,base):
    var = lambda v,t: 1+8*v+t
    edges = list(H.edges())
    with Solver(name="g4",bootstrap_with=base+
                [[-var(u,t),-var(v,t)] for u,v in edges for t in range(8)]) as sat:
        for rr in rings:
            bans = [-var(n+i,t) for t,r in enumerate(rr) for i in range(5) if r>>i&1]
            sat.conf_budget(3000)
            if sat.solve_limited(assumptions=bans) is not True:
                continue
            model = set(sat.get_model())
            pp = [sum(1<<v for v in H if var(v,t) in model) for t in range(8)]
            assert all(not ((p>>u&1) and (p>>v&1)) for p in pp for u,v in edges)
            assert all(sum(p>>v&1 for p in pp)>=3 for v in H)
            assert all(r in pent and not ((p>>n)&r) for r,p in zip(rr,pp))
            assert all(sum(r>>i&1 for r in rr)>=3 for i in range(5))
            return F(sum(cost[p>>n] for p in pp),8),[p|(r<<(n+5)) for p,r in zip(pp,rr)]
    return None,[]

def masks(G):
    S = [0]
    for v in range(len(G)):
        adj = sum(1<<u for u in G[v] if u<v)
        S += [s|(1<<v) for s in S if not s&adj]
    return S

def exact(H,n):
    S = masks(H)
    closed = [(1<<v)|sum(1<<u for u in H[v]) for v in range(n)]
    cols = [s for s in S if all(s&b for b in closed)]
    A = ((np.asarray(cols,dtype=np.int64)[None,:]>>np.arange(n+5)[:,None])&1).astype(float)
    r = linprog([cost[s>>n] for s in cols],A_ub=-A,b_ub=np.full(n+5,-3/8),
                A_eq=np.ones((1,len(cols))),b_eq=[1],method="highs-ds")
    assert r.success,(r.message,sorted(H.edges()))
    rat = lambda z: F(float(z)).limit_denominator(10**7)
    p = [(s,rat(x)) for s,x in zip(cols,r.x) if x>0]
    assert sum(x for _,x in p)==1 and min(x for _,x in p)>=0
    assert min(sum(x for s,x in p if s>>v&1) for v in H)>=F(3,8)
    opt = sum(x*cost[s>>n] for s,x in p)
    w = list(map(rat,-r.ineqlin.marginals))
    assert min(w)>=0
    d = lcm(*(x.denominator for x in w))
    W = [int(x*d) for x in w]
    nz = [(1<<v,x) for v,x in enumerate(W) if x]
    intercept = min(d*cost[s>>n]-sum(x for b,x in nz if s&b) for s in S)
    assert opt==(intercept+F(3,8)*sum(W))/d
    return opt,p,W+[d]*5

for n in range(4,17,2):
    maps[n] = generate(n)
    print("order",n,"unoriented connected simple cubic plane maps",len(maps[n]),
          "elapsed",round(monotonic()-start,1),flush=True)
    if n not in (4,8,14,16):
        continue
    base = [[1+8*v+t for t in ts] for v in range(n+5) for ts in combinations(range(8),6)]
    hist,classes,extensions = Counter(),Counter(),Counter()
    for idx,R in enumerate(maps[n]):
        G = nx.from_dict_of_lists(dict(enumerate(R)))
        kind = ("bridged" if nx.has_bridges(G) else
                "polyhedral" if nx.node_connectivity(G)==3 else "2-connected")
        classes[kind] += 1
        if n>=14 and kind=="polyhedral":
            continue
        for H in patches(G,R):
            bound,tt = tickets(H,n,base)
            if bound == 0:
                opt = F(0)
            else:
                opt,p,W = exact(H,n)
                if opt>0 and (not hist[kind,str(opt)] or opt>F(1,8)):
                    J = H.copy()
                    J.add_edges_from((n+i,n+5+i) for i in range(5))
                    nx.add_cycle(J,range(n+5,n+10))
                    assert all(d==3 for _,d in J.degree()) and not nx.number_of_selfloops(J)
                    assert nx.check_planarity(J)[0] and not any(nx.triangles(J).values())
                    S = masks(J)
                    aw,win = max((sum(x for v,x in enumerate(W) if s>>v&1),s) for s in S)
                    gap = 3*sum(W)-8*aw
                    assert gap==8*W[-1]*(opt-F(1,8))
                    print("positive",n,kind,str(opt),"joined edges",sorted(J.edges()),
                          "sets",len(S),"alpha",max(map(int.bit_count,S)),"weights",W,
                          "alpha_w",aw,"attained",hex(win),"gap",gap,"patch primal",
                          [(hex(s),str(x)) for s,x in p],"joined tickets",list(map(hex,tt)),flush=True)
                    if gap>0:
                        raise SystemExit("strict certificate")
            hist[kind,str(opt)] += 1
            extensions[bool(tt)] += 1
        if monotonic()-start>267:
            print("partial",n,idx+1,"maps processed; classes",dict(classes),
                  "loss histogram",dict(hist),"8-ticket extension",dict(extensions),flush=True)
            raise SystemExit
    print("complete",n,"maps by class",dict(classes),"placements by class and exact loss",
          dict(hist),"8-ticket extension",dict(extensions),flush=True)
```
