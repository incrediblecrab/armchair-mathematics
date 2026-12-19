```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
import time

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

deadline = time.monotonic() + 250
P = range(5)
dirs = [((i-1)%5,(i+1)%5) for i in P]
allow = [sum(1<<j for j in ds) for ds in dirs]
bound = Fraction(8,3)
word = (0,0,0,2,2)
pairs = [list(combinations([i for i in P if m>>i&1],2)) for m in range(32)]
cross = [[any(a<x<b<y or x<a<y<b for a,b in ps for x,y in qs)
          for qs in pairs] for ps in pairs]

def clock():
    if time.monotonic()>deadline:
        raise TimeoutError

def edgekey(g):
    return tuple(sorted(tuple(sorted(e)) for e in g.edges()))

def ray(xs):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in xs]
    d = lcm(*(f.denominator for f in fs))
    z = [int(f*d) for f in fs]
    k = gcd(*z)
    assert k and min(z)>=0
    return [t//k for t in z]

@lru_cache(maxsize=9000)
def exact(n,E):
    clock()
    g = nx.empty_graph(n)
    g.add_edges_from(E)
    masks = sorted(sum(1<<v for v in I) for I in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>v)&1 for v in range(n)] for m in masks],dtype=float)
    sol = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert sol.success,sol.message
    w = ray(sol.x)
    k = ray(-sol.ineqlin.marginals)
    law = [(m,j) for m,j in zip(masks,k) if j]
    assert all(not ((m>>a)&(m>>b)&1) for m,j in law for a,b in E)
    hits = min(sum(j for m,j in law if m>>v&1) for v in range(n))
    A = max(sum(w[v] for v in range(n) if m>>v&1) for m in masks)
    W = sum(w)
    assert A*sum(j for m,j in law)==W*hits
    return Fraction(W,A)

def oldgraph(slots,groups):
    g = nx.empty_graph(15)
    g.add_edges_from((10+i,10+(i+1)%5) for i in P)
    g.add_edges_from((i,10+i) for i in P)
    imgs = []
    for h in P:
        if groups[h] is None:
            types = [(5+h,sum(1<<i for i in P if h in slots[i]),allow[h])]
        else:
            types = [(5+h,0,allow[h])]
            for m,ds in sorted(set(groups[h])):
                v = len(g)
                g.add_node(v)
                types.append((v,m,ds))
        for v,m,ds in types:
            g.add_edges_from((v,i) for i in P if m>>i&1)
        imgs.append(types)
    for h in P:
        j = (h+1)%5
        g.add_edges_from((a,b) for a,m,s in imgs[h] for b,k,t in imgs[j]
                         if s>>j&1 and t>>h&1)
    return g

@lru_cache(None)
def parts(at):
    states = {()}
    for i in at:
        bit = 1<<i
        nxt = set()
        for bs in states:
            nxt.add(tuple(sorted((*bs,bit))))
            for k,m in enumerate(bs):
                if not m&bit and m.bit_count()<3:
                    z = list(bs)
                    z[k] |= bit
                    nxt.add(tuple(sorted(z)))
        states = nxt
    return sorted(bs for bs in states if not any(cross[a][b] for a,b in combinations(bs,2)))

residual = []
def recover(slots,groups,occupied,order):
    g = oldgraph(slots,groups)
    q = exact(len(g),edgekey(g))
    if q<=bound:
        return
    if not order:
        stars = []
        for h in P:
            if groups[h] is None:
                gs = [(1<<i,allow[h]) for i in P for y in slots[i] if y==h]
            else:
                gs = groups[h]
            stars.extend((h,m,ds) for m,ds in gs)
        assert all(sum(bool(m>>i&1) for h,m,ds in stars)==2 for i in P)
        residual.append((slots,tuple(stars)))
        return
    h,*tail = order
    at = tuple(i for i in P for y in slots[i] if y==h)
    for bs in parts(at):
        if any(cross[a][b] for a in bs for b in occupied):
            continue
        opts = [((allow[h],) if m.bit_count()==1 else
                 tuple(1<<y for y in dirs[h]) if m.bit_count()==2 else (0,)) for m in bs]
        for gs in sorted({tuple(sorted(zip(bs,ds))) for ds in product(*opts)}):
            z = list(groups)
            z[h] = gs
            recover(slots,tuple(z),occupied+bs,tail)

# Keep the entire first-neighbor skeleton, including separately occurring
# vertices of identical type. Its faces separate the remaining C5-colored H.
def embeddings(stars):
    g = nx.empty_graph(10+len(stars))
    g.add_edges_from((5+i,5+(i+1)%5) for i in P)
    g.add_edges_from((5+i,i) for i in P)
    for j,(h,m,ds) in enumerate(stars):
        g.add_edges_from((10+j,i) for i in P if m>>i&1)
    rot = [tuple(sorted(g[x])) for x in range(len(g))]
    for i in P:
        rot[5+i] = (5+(i-1)%5,5+(i+1)%5,i)
    flips = [v for v in g if v not in range(5,10) and g.degree(v)==3]
    assert nx.is_connected(g)
    seen = set()
    for bits in range(1<<len(flips)):
        R = rot.copy()
        for j,v in enumerate(flips):
            if bits>>j&1:
                R[v] = R[v][::-1]
        visited = set()
        faces = []
        for x in range(len(g)):
            for y in R[x]:
                if (x,y) in visited:
                    continue
                a,b = x,y
                face = set()
                while (a,b) not in visited:
                    visited.add((a,b))
                    face.add(a)
                    z = R[b]
                    a,b = b,z[(z.index(a)+1)%len(z)]
                assert (a,b)==(x,y)
                faces.append(face)
        if len(g)-g.number_of_edges()+len(faces)!=2:
            continue
        assert set(range(5,10)) in faces
        # A face is relevant only through the unsaturated stars incident to it.
        # Distinct faces, even with identical boundary contacts, keep distinct IDs.
        contacts = tuple(sorted(tuple(j for j,(h,m,ds) in enumerate(stars)
                                      if ds and 10+j in face)
                                for face in faces if any(ds and 10+j in face
                                                         for j,(h,m,ds) in enumerate(stars))))
        if contacts not in seen:
            seen.add(contacts)
            yield g,contacts

def facegraph(skel,stars,contacts,incident):
    g = skel.copy()
    for f in range(len(contacts)):
        active = [j for j,fs in enumerate(incident) if f in fs]
        if not active:
            continue
        base = len(g)
        g.add_edges_from((base+i,base+(i+1)%5) for i in P)
        for j in active:
            h,m,ds = stars[j]
            g.add_edges_from((10+j,base+y) for y in P if ds>>y&1)
        for j,k in combinations(active,2):
            h,m,ds = stars[j]
            t,r,dt = stars[k]
            if ds>>t&1 and dt>>h&1:
                g.add_edge(10+j,10+k)
    return g

@lru_cache(maxsize=10000)
def eight(n,E):
    clock()
    def x(v,k):
        return 1+8*v+k
    cnf = []
    for v in range(n):
        row = [x(v,k) for k in range(8)]
        cnf.extend(list(c) for c in combinations(row,6))
        cnf.extend([-u for u in c] for c in combinations(row,4))
    for a,b in E:
        cnf.extend([-x(a,k),-x(b,k)] for k in range(8))
    # Exactly three hits per cap vertex in eight rows means seven pairs and
    # one singleton. Once the singleton is specified the pair counts are forced.
    with Solver(name="g4",bootstrap_with=cnf) as sat:
        for singleton in P:
            rows = [(singleton,)]
            for j,count in enumerate((1,2,2,1,1)):
                i = (singleton+j)%5
                rows.extend([(i,(i+2)%5)]*count)
            assert all(sum(i in r for r in rows)==3 for i in P)
            pins = [x(5+i,k) if i in r else -x(5+i,k)
                    for k,r in enumerate(rows) for i in P]
            if sat.solve(assumptions=pins):
                pos = set(u for u in sat.get_model() if u>0)
                c = [sum(1<<k for k in range(8) if x(v,k) in pos) for v in range(n)]
                assert all(a.bit_count()==3 for a in c)
                assert all(not c[a]&c[b] for a,b in E)
                return True
    return False

# Pair counts for singleton 0: for pairs (0,2),(1,3),(2,4),(3,0),(4,1)
# they are 1,2,2,1,1 respectively.
stats = Counter()
left = []
try:
    opts = [list(combinations_with_replacement(sorted(dirs[h]),2)) for h in word]
    for slots in product(*opts):
        contacts = [sum(h in s for s in slots) for h in P]
        order = sorted((h for h in P if contacts[h]>=2),key=lambda h:(-contacts[h],h))
        recover(slots,(None,)*5,(),order)
    assert len(residual)==44
    print("recovered leaves by padded incidence assignment",
          dict(Counter(s for s,stars in residual)),flush=True)
    for slots,stars in residual:
        num = 0
        for skel,contacts in embeddings(stars):
            num += 1
            inc = tuple(tuple(f for f,S in enumerate(contacts) if j in S)
                        for j in range(len(stars)))
            g = facegraph(skel,stars,contacts,inc)
            if eight(len(g),edgekey(g)):
                stats["union-of-incident-faces: 8 rows"] += 1
                continue
            # A two-contact star has only one free edge and can use only one
            # incident face. A one-contact star is a leaf of the skeleton.
            choices = [[(f,) for f in fs] if fs else [()] for fs in inc]
            assert all(len(fs)<=1 or m.bit_count()==2 for fs,(h,m,ds) in zip(inc,stars))
            for chosen in product(*choices):
                g = facegraph(skel,stars,contacts,chosen)
                E = edgekey(g)
                if eight(len(g),E):
                    stats["one chosen face: 8 rows"] += 1
                    continue
                q = exact(len(g),E)
                stats["one chosen face: exact "+str(q)] += 1
                if q>bound:
                    left.append((slots,stars,chosen,E,str(q)))
        stats["leaves with no disk embedding" if num==0 else "leaves with disk embedding"] += 1
    print("COMPLETE",dict(stats),"residual choices",len(left),flush=True)
    if left:
        print("first residual compression, NOT a witness:",left[0],flush=True)
    else:
        print("ALL ORDERS: a connected C5-colorable patch of order >=11 with "
              "five distinct cofacial ports in cap order has capped chi_f <= 8/3.")
except TimeoutError:
    print("INCOMPLETE",dict(stats),"recovered leaves",len(residual),
          "remaining compressed examples found",len(left),flush=True)
```
