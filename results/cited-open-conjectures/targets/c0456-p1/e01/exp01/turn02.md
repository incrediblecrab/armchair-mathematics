```python
from itertools import combinations, product
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

P = nx.Graph()
for i in range(5):
    P.add_edges_from(combinations((3*i+1, 3*i+2, 3*i+3), 2))
    P.add_edge(0, 3*i+1)
P.add_edges_from([(2,6),(5,9),(8,2),(3,12),(11,15),(14,3)])
ok, emb = nx.check_planarity(P)
assert ok
rot = emb.get_data()
def canon(w):
    w = tuple(w)
    return min(a[i:]+a[:i] for a in (w,w[::-1]) for i in range(len(a)))
def walks(r):
    e = nx.PlanarEmbedding()
    e.set_data(r)
    e.check_structure()
    seen = set()
    return [tuple(e.traverse_face(u,v,seen)) for u,v in e.edges if (u,v) not in seen]
faces = walks(rot)
autos = list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
five = [frozenset(s) for s in combinations(range(16),5)
        if all(not P.has_edge(u,v) for u,v in combinations(s,2))]
assert len(five)==133

def patches(ds):
    groups = {}
    for d in ds:
        D = frozenset(d)
        H = P.subgraph(set(P)-D).copy()
        assert nx.is_connected(H)
        old = {canon(w) for w in faces if not D.intersection(w)}
        new = [w for w in walks({u:[v for v in rot[u] if v not in D] for u in H})
               if canon(w) not in old]
        assert len(new)==1, (d,new)
        W = canon(new[0])
        key = min((tuple(sorted(p[v] for v in D)),canon(tuple(p[v] for v in W))) for p in autos)
        if key in groups:
            groups[key][-1] += 1
            continue
        F = {s.intersection(W) for s in five if s.isdisjoint(D)}
        T = sorted((s for s in F if not any(t<s for t in F)),key=lambda s:(len(s),sorted(s)))
        groups[key] = [tuple(sorted(d)),H,W,T,1]
    return list(groups.values())

A = patches([(u,) for u in sorted(P)])
B = patches(sorted(tuple(sorted(e)) for e in P.edges()))
print("embedding-preserving patch representatives (deletion, face-walk length, multiplicity):",
      [[(d,len(w),q) for d,h,w,t,q in side] for side in (A,B)],flush=True)

# The exposed face walk can repeat a cutvertex. Use one position per occurrence,
# not one per distinct vertex. In the annulus the cross-edge ends have the same
# cyclic order on both shores, up to orientation. Cut immediately before the
# first left position: on the right, one position may be split across the cut.
def test(L,R,orientation,budget):
    dl,H,U,T,_ = L
    dr,J,V,S,_ = R
    if orientation: V=V[::-1]
    m,n=len(U),len(V)
    E = {(a,b):k for k,(a,b) in enumerate(product(sorted(set(U)),sorted(set(V))),1)}
    clauses = [[E[a,b] for a in t for b in s] for t in T for s in S]
    for a,c in combinations(sorted(set(U)),2):
        if H[a].keys() & H[c].keys():
            clauses.extend([ -E[a,b],-E[c,b]] for b in set(V))
    for b,d in combinations(sorted(set(V)),2):
        if J[b].keys() & J[d].keys():
            clauses.extend([-E[a,b],-E[a,d]] for a in set(U))
    for a,c in H.subgraph(set(U)).edges:
        for b,d in J.subgraph(set(V)).edges:
            clauses.extend(([-E[a,b],-E[c,d]],[-E[a,d],-E[c,b]]))

    # h[i][j] means the crossing column between rows i-1 and i is >= j.
    # Row i can use the entire closed interval between crossings i and i+1.
    last=len(E)
    def fresh():
        nonlocal last
        last+=1
        return last
    width=2*n
    h=[[fresh() for j in range(width)] for i in range(m+1)]
    for row in h:
        clauses.append([row[0]])
        clauses.extend([-row[j+1],row[j]] for j in range(width-1))
    for i in range(m):
        clauses.extend([-x,y] for x,y in zip(h[i],h[i+1]))
    clauses.append([-h[0][n]])
    clauses.append([h[m][n]])
    for j in range(n+1,width):
        x,y=h[m][j],h[0][j-n]
        clauses.extend(([-x,y],[x,-y]))
    occ=defaultdict(list)
    for i,a in enumerate(U):
        for j,b in enumerate(V+V):
            z=fresh()
            occ[a,b].append(z)
            clauses.append([-z,h[i+1][j]])
            if j+1<width: clauses.append([-z,-h[i][j+1]])
    clauses.extend([-x]+occ[e] for e,x in E.items())

    with Solver(name='g4',bootstrap_with=clauses) as sol:
        while True:
            sol.conf_budget(budget)
            ans=sol.solve_limited()
            if ans is not True: return 'UNSAT' if ans is False else 'OPEN'
            model=set(sol.get_model())
            cross={e for e,x in E.items() if x in model}
            bad=[]
            for a,c in combinations(sorted(set(U)),2):
                common=[b for b in set(V) if (a,b) in cross and (c,b) in cross]
                for b,d in combinations(common,2):
                    bad.append([-E[a,b],-E[c,b],-E[a,d],-E[c,d]])
            if bad:
                for cl in bad: sol.add_clause(cl)
                continue
            G=nx.compose(H,nx.relabel_nodes(J,lambda v:v+16))
            G.add_edges_from((a,b+16) for a,b in cross)
            assert all(len(G[u].keys() & G[v].keys())<=1 for u,v in combinations(G,2))
            planar,rotation=nx.check_planarity(G)
            assert planar
            rotation.check_structure()
            C=nx.complement(G)
            alpha=max(map(len,nx.find_cliques(C)))
            assert len(G)==29 and alpha<=9
            print("HIT: deletions",dl,dr,"right offset 16; cross edges before offset",
                  sorted(cross),"alpha",alpha,"rotation",rotation.get_data(),flush=True)
            return 'HIT'

start=monotonic()
counts=Counter()
open_cases=[]
pairs=sorted(product(A,B),key=lambda p: len(p[0][3])*len(p[1][3]))
for L,R in pairs:
    statuses=[]
    for o in range(2):
        status=test(L,R,o,1200) if monotonic()-start<225 else 'OPEN'
        statuses.append(status)
        if status=='HIT': break
    if 'HIT' in statuses:
        break
    if 'OPEN' in statuses:
        open_cases.append((L[0],R[0],[i for i,s in enumerate(statuses) if s=='OPEN']))
        counts['unresolved labeled pairs']+=L[-1]*R[-1]
    else:
        counts['excluded labeled pairs']+=L[-1]*R[-1]
print("counts",dict(counts),"unresolved representatives and orientations",open_cases,
      "seconds",round(monotonic()-start,1),flush=True)
```
