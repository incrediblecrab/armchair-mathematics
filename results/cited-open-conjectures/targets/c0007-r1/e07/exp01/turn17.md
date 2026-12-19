```python
from itertools import combinations
from collections import Counter
from math import comb
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Close the entire 87-blue-edge budget. For every tight red pair in
# A=N_B(v), its common red neighbours in R=N_R(v) form a 12-set T.
# The same T must work for ALL tight pairs; this is not a symmetry choice.
def atmost(C,p,x,k):
    if k<0: C.append([]); return
    if k<len(x):
        C.extend(CardEnc.atmost(x,k,vpool=p,encoding=EncType.seqcounter).clauses)
def atleast(C,p,x,k): atmost(C,p,[-v for v in x],len(x)-k)
def exact(C,p,x,k):
    atmost(C,p,x,k); atleast(C,p,x,k)
def checked(C):
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof() or []
    n=0
    with Solver(name='m22',bootstrap_with=C) as s:
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            q=list(map(int,w));assert q.pop()==0
            assert not s.propagate(assumptions=[-a for a in q])[0],n
            s.add_clause(q);n+=1
            if not q:return n
        assert not s.propagate()[0]
        return n

# Local lemma: R has 18 vertices, is red-K4-free and AP6-free, and
# has 58 blue edges. Suppose it contains a triangle-free red 12-set T.
# T has e=37 or 38 blue edges; each other vertex i hits T in x_i<=42-e
# blue edges. Every vertex of R has blue degree >=5 (red degree <=12).
# For a red pair i,j outside T their common red neighbours in T are
# blue-complete, hence x_i+x_j>=7. For a red triangle all T are hit.
V=tuple(range(6))
E=tuple(combinations(V,2))
def local(e,query):
    p=IDPool()
    r={a:p.id() for a in E}  # red inside C=R\T
    X=[[p.id() for j in range(42-e)] for i in V]
    forrow=lambda q:[b for i in q for b in X[i]]
    C=[]
    for row in X:
        for a,b in zip(row,row[1:]):C.append([-b,a])
    for i in V:
        # x_i >= red degree of i in C because its blue degree in R is >=5.
        atleast(C,p,X[i]+[-b for a,b in r.items() if i in a],5)
    exact(C,p,forrow(V)+[-v for v in r.values()],58-e)
    C.append(list(r.values())) # C cannot be blue K6.
    for q in E:
        tmp=[];atleast(tmp,p,forrow(q),7)
        C.extend([ -r[q],*c] for c in tmp)
    for q in combinations(V,3):
        tmp=[];atleast(tmp,p,forrow(q),12)
        guard=[-r[a] for a in combinations(q,2)]
        C.extend(guard+c for c in tmp)
    if query=='two red edges':atleast(C,p,list(r.values()),2)
    if query=='hit outside sole pair':
        C.extend([[r[0,1]],[X[2][0]]])
        atmost(C,p,list(r.values()),1)
    return C
for e,query in ((38,'any'),(37,'two red edges'),(37,'hit outside sole pair')):
    print("18-vertex local lemma",e,query,"RUP",checked(local(e,query)),flush=True)

# Thus e(T)=37; C has exactly one red edge, with exactly seven
# blue hits on T in total, all at its endpoints. The four others
# have degree FIVE in R and red neighbourhood exactly T. Each red
# endpoint has >=2 hits since the other has <=5, hence degree >=6.
# Every t in T has degree >=6 already in T (red neighbours blue-complete).
# Consequently these are exactly the four degree-five vertices of R.
# ANY candidate T is their common, uniquely determined red neighbourhood.

# Independently check all 2^15 labelled red neighbourhood graphs,
# compressing isomorphic graphs only after the finite tests. At m=87,
# a minimum-degree vertex has d=6 (R has size <=18; average <7).
# A=N_B(v), R=N_R(v). Let h=e_red(A), x_i=e_blue(i,R).
# d_B(i)=6-deg_red_A(i)+x_i, so write x_i=deg_red_A(i)+y_i.
# e_B(R)=66-h-sum(y)>=58 implies h+sum(y)<=8.
def compositions_le(total,k):
    if k==0:
        yield ();return
    for a in range(total+1):
        for w in compositions_le(total-a,k-1):yield (a,)+w
graphs={}
for idx,g in enumerate(nx.graph_atlas_g()):
    if len(g)!=6:continue
    key=(g.number_of_edges(),tuple(sorted(dict(g.degree()).values())))
    graphs.setdefault(key,[]).append((idx,g))
reps={}
nc=Counter()
uniform=True
for mask in range(1<<15):
    h=mask.bit_count()
    if h>8:continue
    adj=[0]*6
    for i,(a,b) in enumerate(E):
        if mask>>i&1:adj[a]|=1<<b;adj[b]|=1<<a
    if any((sum(1<<j for j in q)&adj[i])==0 for q in () for i in q):raise AssertionError
    # v and five independent red vertices of A would form blue K6.
    if any(all(not (adj[i]&s) for i in V if s>>i&1)
           for s in (63^(1<<j) for j in V)):continue
    cl=[]
    for s in range(1,64):
        q=tuple(i for i in V if s>>i&1)
        if all((adj[i]&s).bit_count()==len(q)-1 for i in q):
            common=63
            for i in q:common&=adj[i]
            cl.append((q,common.bit_count()))
    if any(len(q)>=5 for q,_ in cl):continue
    deg=tuple(a.bit_count() for a in adj)
    # A red clique q has at most M[5-|q|] common red neighbours.
    need=[(q,18+z-(0,18,12,5,0)[len(q)]) for q,z in cl]
    if any(sum(deg[i] for i in q)+8-h<b for q,b in need):continue
    for y in compositions_le(8-h,6):
        x=tuple(a+b for a,b in zip(deg,y))
        m=66-h-sum(y)
        if m>62 or any(m+a>66 for a in x):continue
        if any(sum(x[i] for i in q)<b for q,b in need):continue
        # A tight pair has exactly twelve common red vertices in R:
        # even allowing disjoint hits, its six total hits miss at least
        # twelve; the red-pair common-neighbour bound is twelve.
        tight=[q for q,z in cl if len(q)==2 and z==0 and sum(x[i] for i in q)==6]
        touched={i for q in tight for i in q}
        good=(m==58 and bool(tight) and all(i in touched or a==0 for i,a in enumerate(x)))
        uniform &= good
        assert good,(mask,x,m,tight)
        nc[h]+=1
        g=nx.Graph();g.add_nodes_from(V);g.add_edges_from(q for j,q in enumerate(E) if mask>>j&1)
        key=(h,tuple(sorted(deg)))
        for idx,G in graphs[key]:
            gm=nx.algorithms.isomorphism.GraphMatcher(G,g)
            vals=[tuple(x[t[i]] for i in V) for t in gm.isomorphisms_iter()]
            if vals:
                reps[idx,min(vals)]=m
                break
        else:raise AssertionError
print("87 labelled profiles including labelled A:",dict(nc),
      "unlabelled marked profiles:",sorted(reps.items()),flush=True)
assert len(reps)==4 and uniform

# Every positive x_i belongs to a tight pair. Uniqueness forces its
# entire row to miss the SAME T. v misses T as well. Hence T's entire
# blue cut in K25 consists of its seven hits in R. Removing T leaves
# 87-37-7=43 edges on 13 vertices, exceeding the AP6-free cap 42.
outside=87-37-7
print("all 87-edge maximal-p placements excluded:",
      "blue edges on complement of unique T",outside,"AP6-free cap",4*13-10,
      "new global budget 88..90; at most TWO empty peeling slots per orientation",
      flush=True)
assert outside>4*13-10
```
