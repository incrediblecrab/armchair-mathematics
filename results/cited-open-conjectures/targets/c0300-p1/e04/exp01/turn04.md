```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from random import Random
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = monotonic()
rng = Random(260803)
seeds = [nx.from_graph6_bytes(s) for s in (
    b"G]`H?c", b"OUOh?cH@?C_D_?O?_A??H", b"OUOh?cH@?C_E_?O?_@??H",
    b"OcP`_oG@GC?H?H?ES???E")] + [nx.dodecahedral_graph()]

def normalized(G):
    return nx.convert_node_labels_to_integers(G, ordering="sorted")

def edits(G):
    n = len(G)
    yield G
    for v in G:
        H = G.copy()
        H.remove_node(v)
        yield H
    for u,v in G.edges:
        for k in range(3):
            H = G.copy()
            H.remove_edge(u,v)
            if k:
                nx.add_path(H,[u,*range(n,n+k),v])
            yield H
    for u,v in combinations([v for v in G if G.degree(v)==2],2):
        for k in range(6):
            if k==0 and G.has_edge(u,v):
                continue
            H=G.copy()
            nx.add_path(H,[u,*range(n,n+k),v])
            yield H

def cofacial(G,T):
    H=G.copy()
    H.add_edges_from((-1,v) for v in T)
    return nx.check_planarity(H)[0]

def ear_sample():
    G=rng.choice(seeds[:4]).copy()
    for _ in range(rng.randint(2,4)):
        ps=list(combinations([v for v in G if G.degree(v)==2],2))
        rng.shuffle(ps)
        for u,v in ps:
            if not cofacial(G,(u,v)):
                continue
            k=rng.randint(2 if G.has_edge(u,v) else 1,4)
            if len(G)+k>25:
                return G
            nx.add_path(G,[u,*range(len(G),len(G)+k),v])
            break
        else:
            break
    return G

def add(G,source):
    G=normalized(G)
    deg=tuple(d for _,d in G.degree())
    if min(deg)<2 or max(deg)>3 or deg.count(2)<3:
        return
    if not nx.is_biconnected(G) or any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]:
        return
    ports={v for v in G if G.degree(v)==2}
    dist=nx.all_pairs_shortest_path_length(G)
    key=(len(G),len(ports),tuple(sorted(tuple(sorted(d[p] for p in ports)) for _,d in dist)))
    if not any(nx.is_isomorphic(G,H) for H in buckets[key]):
        buckets[key].append(G)
        graphs.append((source,G))

buckets=defaultdict(list)
graphs=[]
for G in seeds:
    for H in edits(G):
        add(H,"one-edit")
for _ in range(260):
    add(ear_sample(),"extra ears")
print("valid nonisomorphic unrooted graphs",dict(Counter(s for s,_ in graphs)),flush=True)

# Exact universal transportation test for the sufficient region:
# h[7]=0; pair masses a,b,c <=2 and a+b+c<=4, in units of 1/8.
ineq=[((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),
      ((1,0,0),2),((0,1,0),2),((0,0,1),2),
      ((1,1,0),3),((1,0,1),3),((0,1,1),3),
      ((-1,-1,-1),-1),((1,1,1),4)]
def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))
extreme=set()
for rows in combinations(ineq,3):
    cols=list(zip(*(q for q,d in rows)))
    rhs=tuple(d for q,d in rows)
    d=det(*cols)
    if d:
        x=tuple(F(det(*(cols[:i]+[rhs]+cols[i+1:])),d) for i in range(3))
        if all(sum(u*v for u,v in zip(q,x))<=z for q,z in ineq):
            a,b,c=x
            extreme.add((a+b+c-1,3-a-b,3-a-c,a,3-b-c,b,c,0))
slacks=[]
for i in range(256):
    S=[s for s in range(8) if i>>s&1]
    T=[t for t in range(8) if all(t&s for s in S)]
    slacks.append(8-max(sum(h[s] for s in S) for h in extreme)
                   -max(sum(h[t] for t in T) for h in extreme))
assert min(slacks)>=0
print("exact transport vertices/cuts/min slack",len(extreme),len(slacks),min(slacks),flush=True)

def sat83(G):
    def var(v,c):
        return 8*v+c+1
    with Solver(name="g4") as s:
        for v in G:
            for C in combinations(range(8),6):
                s.add_clause([var(v,c) for c in C])
        for u,v in G.edges:
            for c in range(8):
                s.add_clause([-var(u,c),-var(v,c)])
        u,v=next(iter(G.edges))
        for x,C in ((u,range(3)),(v,range(3,6))):
            for c in range(8):
                s.add_clause([var(x,c) if c in C else -var(x,c)])
        s.conf_budget(30000)
        if s.solve_limited() is not True:
            return False
        pos=set(i for i in s.get_model() if i>0)
        cols=[{c for c in range(8) if var(x,c) in pos} for x in range(len(G))]
        assert min(map(len,cols))>=3 and all(not cols[u]&cols[v] for u,v in G.edges)
        return True

def reconstruct(x,limit):
    rs=[F(float(z)).limit_denominator(limit) for z in x]
    d=lcm(*(q.denominator for q in rs))
    return d,[q.numerator*(d//q.denominator) for q in rs]

def local_test(G,T,maximal):
    n=len(G)
    tb=sum(1<<v for v in T)
    # Every independent set extends to a globally maximal one. Remove the
    # extra terminals: this preserves its exact mask and dominates its interior.
    sets=set()
    for C in maximal:
        sub=C&tb
        while True:
            if sub!=tb:
                sets.add((C&~tb)|sub)
            if not sub:
                break
            sub=(sub-1)&C&tb
    sets=sorted(sets)
    masks=[sum(1<<i for i,t in enumerate(T) if I>>t&1) for I in sets]
    inc=np.array([[I>>v&1 for I in sets] for v in range(n)],dtype=np.int8)
    pair=np.array([[int(m==s) for m in masks] for s in (3,5,6)],dtype=np.int8)
    interior=sorted(set(G)-set(T))
    B=np.vstack((-inc[interior],pair,pair.sum(axis=0)))
    A=np.vstack((np.ones(len(sets),dtype=int),inc[list(T)]))
    b=np.array([-3]*len(interior)+[2,2,2,4])
    a=np.array([8,3,3,3])
    res=linprog(np.zeros(len(sets)),A_ub=B,b_ub=b,A_eq=A,b_eq=a,method="highs-ds")
    if res.success:
        js=np.flatnonzero(res.x>0)
        for lim in (10000,10**7):
            d,z=reconstruct(res.x[js],lim)
            if min(z)<0:
                continue
            h=[0]*8
            cover=[0]*n
            for j,k in zip(js,z):
                I=sets[j]
                assert all(not ((I>>u&1) and (I>>v&1)) for u,v in G.edges)
                h[masks[j]]+=k
                for v in G:
                    cover[v]+=k*((I>>v)&1)
            if (sum(h)==8*d and min(cover)>=3*d and all(cover[t]==3*d for t in T)
                and max(h[s] for s in (3,5,6))<=2*d and h[7]==0
                and sum(h[s] for s in (3,5,6))<=4*d):
                cert=[(sets[j],k) for j,k in zip(js,z) if k]
                return "safe",(tuple(F(y,d) for y in h),d,cert)
        return "unresolved",None
    assert res.status==2,res.message
    # Independently certify failure of this sufficient region, not of 8/3.
    M=np.vstack((B,A))
    rhs=np.r_[b,a]
    dual=linprog(np.zeros(len(rhs)),A_ub=np.vstack((-M.T,rhs)),
                 b_ub=np.r_[np.zeros(len(sets)),-1],bounds=[(0,None)]*len(b)+[(None,None)]*len(a),
                 method="highs-ds")
    if dual.success:
        for lim in (10000,10**7):
            _,z=reconstruct(dual.x,lim)
            zz=np.array(z,dtype=object)
            if min(z[:len(b)])>=0 and min(zz@M)>=0 and zz@rhs<0:
                return "outside",z
    return "unresolved",None

stats=Counter()
records=[]
outside=[]
example=None
by_source=Counter()
for source,G in graphs:
    if monotonic()-start>258:
        break
    stats["unrooted processed"]+=1
    if not sat83(G):
        stats["unrooted SAT uncertified"]+=1
        continue
    maximal=[sum(1<<v for v in C) for C in nx.find_cliques(nx.complement(G))]
    autos=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    seen=set()
    code=nx.to_graph6_bytes(G,header=False).strip().decode()
    for T in combinations(sorted(v for v in G if G.degree(v)==2),3):
        if T in seen:
            continue
        seen.update(tuple(sorted(f[t] for t in T)) for f in autos)
        if not cofacial(G,T):
            continue
        a=G.subgraph(T).number_of_edges()
        b=3+sum(d==3 for _,d in G.degree())
        status,cert=local_test(G,T,maximal)
        stats[(status,a)]+=1
        by_source[(source,status)]+=1
        if status!="safe":
            outside.append((code,T,b,a,status))
            continue
        records.append((b,a))
        h,d,w=cert
        rank=(b,a,-len(w))
        if example is None or rank>example[0]:
            example=(rank,code,T,tuple(map(str,h)),d,w)
print("local outcomes",dict(stats),"by source",dict(by_source))
print("outside or unresolved cases (graph6, terminals, branches, terminal edges, status)",
      len(outside),outside[:30])
print("exact witness (rank, graph6, terminals, mask histogram in eighths,"
      " denominator within eighths, vertex bitsets with multiplicities)",example)
hist=Counter(records)
total=big=adj=both=0
keys=sorted(hist)
for i,(b,a) in enumerate(keys):
    for e,f in keys[i:]:
        n,m=hist[b,a],hist[e,f]
        count=6*(n*m if (b,a)!=(e,f) else n*(n+1)//2)
        total+=count
        big+=count*(b+e>20)
        adj+=count*bool(a or f)
        both+=count*bool(a and f)
print("certified joins (all six matchings, before graph isomorphism)",total,
      "beyond 20 branches",big,"adjacent on >=1 side",adj,"adjacent both",both,
      "piece histogram",dict(sorted(hist.items())),"elapsed",round(monotonic()-start,1))
```
