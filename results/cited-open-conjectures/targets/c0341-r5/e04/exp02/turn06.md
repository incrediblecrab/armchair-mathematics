```python
from itertools import combinations
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# In a planar graph on 4t vertices with alpha=t, every 4-color class
# has t vertices. A separating clique S of size <=3 splits such a
# graph into two disjoint tight induced pieces:
# For sides X,Y excluding S, alpha(X)+alpha(Y)=t (use the unused color).
# For s in S the losses alpha(X)-alpha(X-N(s)), and likewise on Y,
# sum to 1 (use the color of s). Assign s to the side paying the loss.
# Each part retains its old alpha and consequently has order 4*alpha.
# Both sides are nonempty. A K4 in a larger connected plane graph gives
# a clique separator (some triangular region of its drawing contains
# other vertices). Thus terminal pieces are K4 or K4-free. Test the
# 8-vertex case abstractly, and use the exact geometry for 12 and 16.
start=monotonic()
atlas=[g for g in nx.graph_atlas_g() if len(g)==7]
def indep2(g):
    return not any(all(not g.has_edge(u,v) for u,v in combinations(s,2)) for s in combinations(g,3))
def k4free(g):
    return not any(all(g.has_edge(u,v) for u,v in combinations(s,2)) for s in combinations(g,4))
eight=[]
for g in atlas:
    if not indep2(g) or not k4free(g):continue
    for m in range(128):
        h=g.copy();h.add_node(7);h.add_edges_from((7,i) for i in range(7) if m>>i&1)
        if indep2(h) and k4free(h) and nx.check_planarity(h)[0] and not any(nx.is_isomorphic(h,t) for t in eight):
            eight.append(h)
def tripack(g,target):
    tri=[set(combinations(s,2)) for s in combinations(sorted(g),3) if all(g.has_edge(*e) for e in combinations(s,2))]
    def choose(j,once,twice,taken):
        if len(taken)>=target:return taken
        if len(taken)+len(tri)-j<target:return None
        for i in range(j,len(tri)):
            if not tri[i]&twice:
                r=choose(i+1,once|tri[i],twice|(once&tri[i]),taken+[tri[i]])
                if r is not None:return r
        return None
    return choose(0,set(),set(),[])
for g in eight:
    print('tight K4-free order 8',nx.to_graph6_bytes(g,header=False).strip(),sorted(dict(g.degree()).values()),
          '8 triangles with load <=2:',tripack(g,8) is not None,flush=True)

faces=[[0,6,7,1,12,13,2,9,8],[3,4,16,5],[0,6,7,1,14,4,3,11,10],
       [0,8,9,2,15,5,3,11,10],[1,12,13,2,15,5,16,4,14]]
def edge(a,b):return tuple(sorted((a,b)))
base={edge(a,b) for f in faces for a,b in zip(f,f[1:]+f[:1]) if 16 not in (a,b)}
P=[]; places={}
for fi,f in enumerate(faces):
    for a,b in combinations(range(len(f)),2):
        e=edge(f[a],f[b])
        if 16 not in e and e not in base:
            i=len(P)+1;P.append((fi,a,b,e));places.setdefault(e,[]).append(i)
pool=IDPool(start_from=len(P)+1)
X={e:pool.id(('edge',e)) for e in places}
geometry=[]
for i,(fi,a,b,e) in enumerate(P,1):
    for j,(fj,c,d,r) in enumerate(P[:i-1],1):
        if e==r or fi==fj and (a<c<b<d or c<a<d<b):geometry.append([-i,-j])
for e,x in X.items():
    geometry.append([-x,*places[e]])
    geometry.extend([x,-p] for p in places[e])
V=tuple(range(16)); all4=list(combinations(V,4))
can4={s:tuple(X[e] for e in combinations(s,2) if e not in base) for s in all4
      if all(e in base or e in X for e in combinations(s,2))}
def acl(s):return [X[e] for e in combinations(s,2) if e in X]
def pos(n,a):return [s for s in combinations(range(n),a+1) if all(e not in base for e in combinations(s,2))]

# Necessary for an indecomposable K4-free tight piece: minimum degree
# >=4. At a vertex of degree <=2 the 4-coloring can be changed there.
# At degree 3, two nonadjacent neighbors can be identified in the
# plane after deleting the vertex, giving its neighborhood <=2 colors.
# A balanced 4-coloring cannot admit either single-vertex recoloring.
from pysat.card import CardEnc,EncType
def mindeg(U):
    out=[]
    for v in U:
        fixed=sum(edge(u,v) in base for u in U if u!=v)
        opts=[X[edge(u,v)] for u in U if u!=v and edge(u,v) in X]
        if fixed>=4:continue
        if fixed+len(opts)<4:return [[]]
        out.extend(CardEnc.atleast(opts,bound=4-fixed,vpool=pool,encoding=EncType.seqcounter).clauses)
    return out
def local(U,a):
    U=set(U)
    return ([acl(s) for s in pos(16,a) if U.issuperset(s)]
            +[[-x for x in xs] for s,xs in can4.items() if U.issuperset(s)]
            +mindeg(U))
def classify(U,S,maxsec,offset=0):
    # Every successful triangle pack has q-cost >=3*|U|/2. Forbid
    # just its optional edges, so a single proof covers all supergraphs.
    stop=monotonic()+maxsec; tested=0
    while monotonic()<stop:
        S.conf_budget(30000)
        r=S.solve_limited()
        if r is None:continue
        if not r:return 'excluded',tested
        p=set(v for v in S.get_model() if v>0)
        E=[e for e in base|X.keys() if e[0] in U and e[1] in U and (e in base or X[e] in p)]
        h=nx.Graph();h.add_nodes_from(U);h.add_edges_from(E)
        pack=tripack(h,len(U))
        if pack is None:
            print('not covered by triangle pack',len(U),'outside',sorted(set(V)-set(U)),'edges',sorted(E),flush=True)
            return 'uncovered',tested
        used=set.union(*pack)
        S.add_clause([-X[e] for e in used if e not in base])
        tested+=1
    return 'timeout',tested

with Solver(name='cadical195',bootstrap_with=geometry+local(V,4)) as S:
    t=monotonic()
    print('order 16:',classify(V,S,77),'seconds',round(monotonic()-t,2),flush=True)

# For an order-12 piece the other four vertices must form a K4.
# First discard outside K4s that cannot be drawn, then use symmetries
# preserving the five faces, the zero vertex and all base edges.
G=nx.Graph()
for f in faces:G.add_edges_from(zip(f,f[1:]+f[:1]))
autos=[d for d in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter() if d[16]==16]
counts=Counter(); npacks=0; proofs={}; failed=[]
tt=monotonic()
with Solver(name='cadical195',bootstrap_with=geometry) as geom:
    for s,xs in sorted(can4.items()):
        if s!=min(tuple(sorted(d[v] for v in s)) for d in autos):continue
        if not geom.solve(assumptions=list(xs)):continue
        U=set(V)-set(s)
        if monotonic()-tt>147:
            counts['not started']+=1;continue
        cls=geometry+[[x] for x in xs]+local(U,3)
        with Solver(name='cadical195',bootstrap_with=cls) as S:
            result,packs=classify(U,S,2.0)
            counts[result]+=1;npacks+=packs
            if result!='excluded':failed.append(s)
print('order 12: outside-clique orbit counts',dict(counts),'packs',npacks,'unresolved',failed[:30],
      'symmetries',len(autos),'total seconds',round(monotonic()-start,2),flush=True)
```
