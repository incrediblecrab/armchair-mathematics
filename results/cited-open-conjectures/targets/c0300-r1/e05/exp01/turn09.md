```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
import time

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

# Resolve the three remaining incidence assignments without identifying
# distinct neighbors of a port. Branch on actual edges between these neighbors,
# their degree budgets, and the face containing each remaining attachment.
deadline = time.monotonic() + 250
P = range(5)
dirs = [((i-1)%5,(i+1)%5) for i in P]
allow = [sum(1<<j for j in ds) for ds in dirs]
bound = Fraction(8,3)
slots3 = [
    ((1,1),(1,4),(1,4),(1,3),(1,3)),
    ((1,4),(1,4),(1,1),(1,3),(1,3)),
    ((1,4),(1,4),(1,4),(1,3),(1,3)),
]
Ts = [()] + [(i,) for i in P] + [(i,(i+2)%5) for i in P]
pairs = [list(combinations([i for i in P if m>>i&1],2)) for m in range(32)]
cross = [[any(a<x<b<y or x<a<y<b for a,b in ps for x,y in qs)
          for qs in pairs] for ps in pairs]

def clock():
    if time.monotonic()>deadline:
        raise TimeoutError

def ek(g):
    return tuple(sorted(tuple(sorted(e)) for e in g.edges()))

def ray(xs):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in xs]
    d = lcm(*(f.denominator for f in fs))
    z = [int(f*d) for f in fs]
    k = gcd(*z)
    assert k and min(z)>=0
    return [t//k for t in z]

def exact(g):
    n = len(g)
    E = ek(g)
    masks = sorted(sum(1<<x for x in I) for I in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>x)&1 for x in range(n)] for m in masks],dtype=float)
    sol = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert sol.success,sol.message
    w = ray(sol.x)
    k = ray(-sol.ineqlin.marginals)
    law = [(m,j) for m,j in zip(masks,k) if j]
    assert all(not ((m>>a)&(m>>b)&1) for m,j in law for a,b in E)
    hits = min(sum(j for m,j in law if m>>v&1) for v in range(n))
    den = sum(j for m,j in law)
    adj = [sum(1<<u for u in g[v]) for v in range(n)]
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s&-s
        x = b.bit_length()-1
        return max(mw(s^b),w[x]+mw((s^b)&~adj[x]))
    full = ((1<<n)-1)^sum(1<<(5+i) for i in P)
    br = [sum(w[5+i] for i in t)+mw(full^sum(1<<i for i in t)) for t in Ts]
    W,A = sum(w),max(br)
    assert W*hits==A*den
    return Fraction(W,A),dict(w=w,W=W,A=A,branches=br,law=law,den=den,min_hits=hits)

def eight(g):
    n = len(g)
    def x(v,k):
        return 1+8*v+k
    cnf = []
    for v in range(n):
        row = [x(v,k) for k in range(8)]
        cnf.extend(list(c) for c in combinations(row,6))
        cnf.extend([-u for u in c] for c in combinations(row,4))
    for a,b in g.edges():
        cnf.extend([-x(a,k),-x(b,k)] for k in range(8))
    with Solver(name="g4",bootstrap_with=cnf) as sat:
        for singleton in P:
            rows = [(singleton,)]
            for j,count in enumerate((1,2,2,1,1)):
                i = (singleton+j)%5
                rows.extend([(i,(i+2)%5)]*count)
            pins = [x(5+i,k) if i in r else -x(5+i,k)
                    for k,r in enumerate(rows) for i in P]
            if sat.solve(assumptions=pins):
                pos = set(u for u in sat.get_model() if u>0)
                c = [sum(1<<k for k in range(8) if x(v,k) in pos) for v in range(n)]
                assert all(a.bit_count()==3 for a in c)
                assert all(not c[a]&c[b] for a,b in g.edges())
                return True
    return False

# Store attained upper bounds, not Boolean UNSAT answers.
@lru_cache(maxsize=18000)
def certify(n,E):
    clock()
    g = nx.empty_graph(n)
    g.add_edges_from(E)
    if eight(g):
        return bound
    q,cert = exact(g)
    if q>bound and max(dict(g.degree()).values())<=3 and nx.check_planarity(g)[0]:
        assert not any(nx.triangles(g).values())
        print("STRICT",dict(edges=E,cap=tuple(range(5,10)),ports=tuple(P),**cert),flush=True)
        raise SystemExit
    return q

def ub(g):
    return certify(len(g),ek(g))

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

def skeleton(stars):
    g = nx.empty_graph(10+len(stars))
    g.add_edges_from((5+i,5+(i+1)%5) for i in P)
    g.add_edges_from((5+i,i) for i in P)
    for j,(h,m,s) in enumerate(stars):
        g.add_edges_from((10+j,i) for i in P if m>>i&1)
    return g

def candidates(stars):
    return [(10+j,10+k) for j,(h,m,s) in enumerate(stars)
            for k,(t,r,u) in enumerate(stars[:j]) if s>>t&1 and u>>h&1]

def target(sk,stars,face_masks):
    g = sk.copy()
    for ds in face_masks:
        if not any(ds):
            continue
        base = len(g)
        g.add_edges_from((base+i,base+(i+1)%5) for i in P)
        for j,s in enumerate(ds):
            g.add_edges_from((base+i,10+j) for i in P if s>>i&1)
    # Components without a skeleton neighbor also map to a C5.
    if len(g)==len(sk):
        base = len(g)
        g.add_edges_from((base+i,base+(i+1)%5) for i in P)
    return g

def recover(slots,groups,occ,order,out):
    # Unknown neighbor colors use one unbounded vertex per core color;
    # previously partitioned ones keep separate stars and a contact-free hub.
    stars = tuple((h,m,ds) for h in P if groups[h] is not None
                  for m,ds in groups[h])
    sk = skeleton(stars)
    sk.add_edges_from(candidates(stars))
    g = target(sk,stars,[[s for h,m,s in stars]])
    base = len(sk)
    for h in P:
        if groups[h] is None:
            g.add_edges_from((i,base+h) for i in P if h in slots[i])
    if ub(g)<=bound:
        return
    if not order:
        stars += tuple((h,1<<i,allow[h]) for h in P if groups[h] is None
                       for i in P for y in slots[i] if y==h)
        assert all(sum(bool(m>>i&1) for h,m,s in stars)==2 for i in P)
        out.add(tuple(sorted(stars)))
        return
    h,*tail = order
    at = tuple(i for i in P for y in slots[i] if y==h)
    for bs in parts(at):
        if any(cross[a][b] for a in bs for b in occ):
            continue
        opts = [((allow[h],) if m.bit_count()==1 else
                 tuple(1<<y for y in dirs[h]) if m.bit_count()==2 else (0,)) for m in bs]
        for gs in sorted({tuple(sorted(zip(bs,ds))) for ds in product(*opts)}):
            z = list(groups)
            z[h] = gs
            recover(slots,tuple(z),occ+bs,tail,out)

def embeddings(g,live):
    rot = [tuple(sorted(g[x])) for x in range(len(g))]
    for i in P:
        rot[5+i] = (5+(i-1)%5,5+(i+1)%5,i)
    flips = [v for v in g if not 5<=v<10 and g.degree(v)==3]
    assert nx.is_connected(g) and max(dict(g.degree()).values())<=3
    for bits in range(1<<len(flips)):
        R = rot.copy()
        for j,v in enumerate(flips):
            if bits>>j&1:
                R[v] = R[v][::-1]
        visited = set()
        faces = []
        for x in g:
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
        if len(g)-g.number_of_edges()+len(faces)==2:
            assert set(range(5,10)) in faces
            yield tuple(sorted(tuple(j for j in live if 10+j in face)
                               for face in faces if any(10+j in face for j in live)))

stats = Counter()
left = set()
examples = []

def process(stars):
    sk = skeleton(stars)
    poss = candidates(stars)
    union = sk.copy()
    union.add_edges_from(poss)
    initial = [s for h,m,s in stars]
    if ub(target(union,stars,[initial]))<=bound:
        stats["unrefined certified"] += 1
        return
    for bits in range(1<<len(poss)):
        clock()
        z = sk.copy()
        z.add_edges_from(e for j,e in enumerate(poss) if bits>>j&1)
        if max(dict(z.degree()).values())>3 or not nx.check_planarity(z)[0]:
            continue
        free = [3-z.degree(10+j) for j in range(len(stars))]
        ds = [s if f else 0 for (h,m,s),f in zip(stars,free)]
        if ub(target(z,stars,[ds]))<=bound:
            stats["star edges fixed"] += 1
            continue
        opts = [tuple(1<<i for i in P if s>>i&1) if f==1 and s else (s,)
                for f,s in zip(free,ds)]
        for colors in product(*opts):
            g = target(z,stars,[colors])
            if ub(g)<=bound:
                stats["free colors fixed"] += 1
                continue
            live = tuple(j for j,s in enumerate(colors) if s)
            for faces in set(embeddings(z,live)):
                inc = [tuple(f for f,S in enumerate(faces) if j in S) for j in range(len(stars))]
                choices = [tuple((f,) for f in fs) if len(fs)>1 and r==1 else (fs,)
                           for fs,r in zip(inc,free)]
                for sel in product(*choices):
                    masks = [tuple(s if f in use else 0 for s,use in zip(colors,sel))
                             for f in range(len(faces))]
                    g = target(z,stars,masks)
                    q = ub(g)
                    stats["face targets "+str(q)] += 1
                    if q>bound and ek(g) not in left:
                        left.add(ek(g))
                        examples.append(dict(stars=stars,star_edges=ek(z),masks=masks,
                                             q=str(q),edges=ek(g),planar=nx.check_planarity(g)[0],
                                             maxdeg=max(dict(g.degree()).values())))
try:
    todo = set()
    for slots in slots3:
        contacts = [sum(h in s for s in slots) for h in P]
        order = sorted((h for h in P if contacts[h]>=2),key=lambda h:(-contacts[h],h))
        recover(slots,(None,)*5,(),order,todo)
    print("first-neighbor patterns still needing refinement",len(todo),flush=True)
    for stars in sorted(todo):
        process(stars)
    print("COMPLETE refined leaf counts",dict(stats),"unresolved targets",len(left),flush=True)
    if not left:
        print("ALL ORDERS: a connected C5-colorable patch on >=11 vertices with "
              "five cofacial ports in cap order has capped chi_f <= 8/3.")
    else:
        for ex in examples[:5]:
            print("RESIDUAL, not a witness:",ex,flush=True)
except TimeoutError:
    print("INCOMPLETE",dict(stats),"unresolved found",len(left),flush=True)
print("certification cache",certify.cache_info(),flush=True)
```
