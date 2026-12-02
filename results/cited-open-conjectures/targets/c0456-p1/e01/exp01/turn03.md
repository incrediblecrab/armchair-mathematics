```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver, NoSuchSolverError

P = nx.Graph()
tri = [(3*i+1, 3*i+2, 3*i+3) for i in range(5)]
for a,b,c in tri:
    P.add_edges_from(combinations((a,b,c),2))
    P.add_edge(0,a)
P.add_edges_from([(2,6),(5,9),(8,2),(3,12),(11,15),(14,3)])
ok, emb = nx.check_planarity(P)
assert ok
rot = emb.get_data()
def cyc(w):
    w = tuple(w)
    return min(w[i:]+w[:i] for i in range(len(w)))
def canon(w):
    return min(cyc(w),cyc(tuple(reversed(w))))
def walks(r):
    nxt = {(u,v):(v,ns[i-1]) for v,ns in r.items() for i,u in enumerate(ns)}
    faces = []
    while nxt:
        start = next(iter(nxt))
        dart = start
        face = []
        while True:
            face.append(dart[0])
            dart = nxt.pop(dart)
            if dart == start: break
        faces.append(tuple(face))
    return faces

# Check whether other embeddings of the intact P require additional searches.
# Each triangle is facial: its complement is connected, and it has no chord.
# Contract all five. At each contracted vertex the three nonempty groups of
# external darts determine the expansion uniquely if each group is contiguous.
assert all(nx.is_connected(P.subgraph(set(P)-set(t))) for t in tri)
part = {0:0, **{v:i for i,t in enumerate(tri,1) for v in t}}
Q = nx.Graph()
owner = {}
for a,b in P.edges:
    u,v = part[a],part[b]
    if u != v:
        assert not Q.has_edge(u,v)
        Q.add_edge(u,v)
        owner[u,v],owner[v,u] = a,b
orders = []
for u in range(6):
    ns = sorted(Q[u])
    opts = [(ns[0],)+tail for tail in permutations(ns[1:])]
    if u:
        opts = [w for w in opts if sum(owner[u,v]!=owner[u,w[i-1]]
                                      for i,v in enumerate(w)) == 3]
    orders.append(opts)
planar_orders = sum(len(walks(dict(enumerate(rs)))) == 2-len(Q)+Q.number_of_edges()
                    for rs in product(*orders))
autos = list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
orbit = set()
for p in autos:
    for sgn in (1,-1):
        r = {p[u]:cyc(tuple(p[v] for v in ns[::sgn])) for u,ns in rot.items()}
        orbit.add(tuple(r[u] for u in range(16)))
print("labeled rotations in embedding orbit / expandable planar rotations of contraction:",
      len(orbit),planar_orders,flush=True)
assert len(orbit) <= planar_orders

faces = walks(rot)
five = [frozenset(s) for s in combinations(range(16),5)
        if all(not P.has_edge(u,v) for u,v in combinations(s,2))]
assert len(five)==133
def patch(D):
    D = frozenset(D)
    H = P.subgraph(set(P)-D)
    old = {canon(w) for w in faces if not D.intersection(w)}
    new = [canon(w) for w in walks({u:[v for v in rot[u] if v not in D] for u in H})
           if canon(w) not in old]
    W, = new
    traces = {s.intersection(W) for s in five if s.isdisjoint(D)}
    T = [s for s in traces if not any(t<s for t in traces)]
    return H,W,T

try:
    with Solver(name='cadical195'): pass
    backend='cadical195'
except NoSuchSolverError:
    backend='g4'

def solve(L,R,o,k):
    H,U,T = L
    J,V,S = R
    if o: V=V[::-1]
    V = V[k:]+V[:k]+(V[k],)
    # Cut the annulus between two consecutive left boundary occurrences. The
    # right occurrence at the cut can be used at either end of the linear order.
    # Selected cells in the resulting rectangle must be coordinatewise ordered.
    A,B = sorted(set(U)),sorted(set(V))
    E = {e:i for i,e in enumerate(product(A,B),1)}
    clauses = [[E[a,b] for a in t for b in s] for t in T for s in S]
    for a,c in combinations(A,2):
        if H[a].keys() & H[c].keys():
            clauses.extend([-E[a,b],-E[c,b]] for b in B)
    for b,d in combinations(B,2):
        if J[b].keys() & J[d].keys():
            clauses.extend([-E[a,b],-E[a,d]] for a in A)
    for a,c in H.subgraph(A).edges:
        for b,d in J.subgraph(B).edges:
            clauses.extend(([-E[a,b],-E[c,d]],[-E[a,d],-E[c,b]]))
    loc = defaultdict(list)
    for i,a in enumerate(U):
        for j,b in enumerate(V):
            loc[a,b].append((i,j))
    cell = {}
    top = len(E)
    for e,ps in loc.items():
        if len(ps)==1:
            cell[ps[0]]=E[e]
        else:
            for p in ps:
                top+=1
                cell[p]=top
                clauses.append([-top,E[e]])
            clauses.append([-E[e]]+[cell[p] for p in ps])
    for i,l in combinations(range(len(U)),2):
        for j,h in combinations(range(len(V)),2):
            clauses.append([-cell[i,h],-cell[l,j]])

    with Solver(name=backend,bootstrap_with=clauses) as sl:
        while True:
            sl.conf_budget(18000)
            sat=sl.solve_limited()
            if sat is not True: return 'UNSAT' if sat is False else 'OPEN'
            vals=set(sl.get_model())
            cross={e for e,x in E.items() if x in vals}
            bad=[]
            for a,c in combinations(A,2):
                neighbors=[b for b in B if (a,b) in cross and (c,b) in cross]
                for b,d in combinations(neighbors,2):
                    bad.append([-E[a,b],-E[c,b],-E[a,d],-E[c,d]])
            if bad:
                for cl in bad: sl.add_clause(cl)
                continue
            G=nx.compose(H,nx.relabel_nodes(J,lambda v:v+16))
            G.add_edges_from((a,b+16) for a,b in cross)
            ok,r=nx.check_planarity(G)
            assert ok and len(G)==29
            r.check_structure()
            assert max(len(set(G[u])&set(G[v])) for u,v in combinations(G,2))<=1
            witness=max(nx.find_cliques(nx.complement(G)),key=len)
            assert len(witness)<=9
            print("HIT: cross before offset 16",sorted(cross),"alpha",len(witness),
                  "independent set",witness,"rotation",r.get_data(),flush=True)
            return 'HIT'

remaining=[(2,(0,1),(0,1)),(2,(0,4),(1,)),(0,(2,6),(0,)),
           (0,(1,2),(0,1)),(0,(0,1),(0,1)),(0,(0,4),(0,1)),
           (0,(0,7),(0,1)),(0,(2,3),(0,1))]
start=monotonic()
counts=Counter()
opens=[]
hit=False
for u,e,orientations in remaining:
    L,R=patch((u,)),patch(e)
    local=Counter()
    for o,k in product(orientations,range(len(R[1]))):
        status=solve(L,R,o,k) if monotonic()-start<245 else 'OPEN'
        local[status]+=1
        counts[status]+=1
        if status=='OPEN': opens.append((u,e,o,k))
        if status=='HIT':
            print("hit deletions",u,e,"orientation/seam",o,k,flush=True)
            hit=True
            break
    print("deletions",u,e,dict(local),"elapsed",round(monotonic()-start,1),flush=True)
    if hit: break
print("fixed-seam totals",dict(counts),"unresolved",opens,flush=True)
```
