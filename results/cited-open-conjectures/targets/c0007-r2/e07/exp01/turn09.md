```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

# Revisit the disjoint-12 branch. Previously most projected apex
# neighbourhoods did not even satisfy density on W+z and V+z.
R=[0x55295ebbc1a0570,0x55295ebbc1e0570,0x55295ebbc1e0470,
   0x24c607cfae1c01f0,0x5aa8aaafc156780]
P=list(combinations(range(12),2))
ALL=4095
graphs=[]
for m in R:
    G=nx.Graph(); G.add_nodes_from(range(12))
    G.add_edges_from(q for j,q in enumerate(P) if m>>j&1)
    graphs.append(G)
idx={q:j+1 for j,q in enumerate(P)}
cnf=[[-idx[a,b],-idx[b,c],-idx[a,c]] for a,b,c in combinations(range(12),3)]
cnf.extend([idx[a,f],idx[b,f],idx[b,e],idx[c,e],idx[c,d]]
           for a,b,c,d,e,f in combinations(range(12),6))
orders=[[] for m in R]
with Solver(name="g4",bootstrap_with=cnf) as s:
    while s.solve():
        pos=set(v for v in s.get_model() if v>0)
        H=nx.Graph(); H.add_nodes_from(range(12))
        H.add_edges_from(q for q in P if idx[q] in pos)
        for i,G in enumerate(graphs):
            gm=nx.isomorphism.GraphMatcher(H,G)
            iso=next(gm.isomorphisms_iter(),None)
            if iso is not None:
                orders[i].append(tuple(iso[k] for k in range(12)))
                break
        else: raise AssertionError("unlisted 12-side")
        s.add_clause([-j if j in pos else j for j in range(1,67)])
assert sum(map(len,orders))==301

sides=[]
for i,G in enumerate(graphs):
    E=list(G.edges()); d=tuple(G.degree(x) for x in G)
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    adj=[sum(1<<y for y in G[x]) for x in G]
    alpha=[0]*4096
    for A in range(1,4096):
        bit=A&-A; v=bit.bit_length()-1
        alpha[A]=max(alpha[A^bit],1+alpha[(A^bit)&~adj[v]])
    canon=[-1]*4096
    for A in range(4096):
        if canon[A]!=-1: continue
        for p in aut:
            canon[sum(1<<p[v] for v in G if A>>v&1)]=A
    # For each exact ordering of W (one per automorphism orbit), insert
    # z in every gap. Unsatisfied internal path edges leave a tautology;
    # otherwise one or two neighbours of z must meet a positive clause.
    admissible=set()
    relevant=[A for A in range(4096) if A.bit_count()>=36-len(E)]
    for o in orders[i]:
        for g in range(13):
            L=o[:g]+(12,)+o[g:]
            constraints=set()
            for S in combinations(range(12),5):
                a,b,c,d0,e,f=sorted((*S,12),key=L.index)
                path=((a,f),(b,f),(b,e),(c,e),(c,d0))
                if any(12 not in q and G.has_edge(*q) for q in path): continue
                constraints.add(sum(1<<(u if v==12 else v) for u,v in path if u==12))
            one=0
            for t in constraints:
                if t.bit_count()==1: one|=t
            two=[t for t in constraints if t.bit_count()==2 and not t&one]
            for A in relevant:
                if A&one==one and all(A&t for t in two): admissible.add(canon[A])
    cand=[(A,A.bit_count(),A.bit_count()-alpha[A],A in admissible)
          for A in relevant if A==canon[A]]
    sides.append((E,d,cand))
    print("12-side",i,"ordered copies",len(orders[i]),"apex orbits passing density/order",
          len(cand),len(admissible),flush=True)

@lru_cache(None)
def local(i,A,D,tau,pivot):
    E,d,_=sides[i]
    base=[d[v]+(A>>v&1)-5 for v in range(12)]
    need=[max(0,-k) for k in base]
    if sum(need)>D: return False
    req=[(u,v,tau-base[u]-base[v]) for u,v in E if A>>u&1 and A>>v&1]
    def search(arr,fixed):
        if sum(arr)>D: return False
        uns=[(k-arr[u]-arr[v],u,v) for u,v,k in req if arr[u]+arr[v]<k]
        if not uns: return True
        h,u,v=max(uns)
        for j in range(h+1):
            if (j and u in fixed) or (h-j and v in fixed): continue
            z=arr.copy(); z[u]+=j; z[v]+=h-j
            if search(z,fixed): return True
        return False
    for u,v in E:
        if base[u]+need[u] or base[v]+need[v]: continue
        if pivot and (need[u] or need[v]): continue
        if not pivot and (A>>u&1) and (A>>v&1): continue
        if search(need,{u,v}): return True
    return False

leaves=[]
hist=Counter()
for i,m in enumerate(R):
    for j,n in enumerate(R):
        for A,a,ta,oa in sides[i][2]:
            for B,b,tb,ob in sides[j][2]:
                dz=17-a-b
                if not 0<=dz<=5: continue
                dw=n.bit_count()-m.bit_count()-6+b
                dv=m.bit_count()-n.bit_count()-6+a
                if min(dw,dv)<0 or not local(i,A,dw,tb,False) or not local(j,B,dv,ta,True): continue
                hist[i,j,oa and ob]+=1
                if oa and ob: leaves.append((i,j,A,B))
print("disjoint-12 orbit counts (W,V,both apex orders possible)",sorted(hist.items()),
      "leaves",leaves,flush=True)

# Exact necessary condition often stronger than vertex-cover cuts:
# in EVERY 13-subset of W U V U {z} there must be >=36 red edges.
# Enforce lazily, using an exact integer test on all 13-subsets after
# each model. Also separate the exact 12-side classes: whenever a red
# pair has 12 common red neighbours, all five listed unordered types
# are allowed. Each such cut blocks only the observed side colouring
# conditional on the two endpoints seeing that side in red.
import numpy as np
from time import monotonic
from threading import Timer
def solve(case, deadline):
    i,j,A,B=case
    V=range(25)
    edges=list(combinations(V,2))
    p=IDPool(); E={}
    for a,b in edges:
        if b<12: t=graphs[i].has_edge(a,b)
        elif a>=12 and b<24: t=graphs[j].has_edge(a-12,b-12)
        elif b==24: t=bool((A>>a if a<12 else B>>(a-12))&1)
        else: t=p.id()
        E[a,b]=t
    def e(a,b): return E[min(a,b),max(a,b)]
    def cl(c):
        q=[]
        for t in c:
            if t is True:return
            if t is not False:q.append(t)
        base.append(q)
    def neg(t):return not t if type(t) is bool else -t
    base=[]
    def card(L,k,lower,guard=()):
        L=list(L);k-=sum(t is True for t in L);L=[t for t in L if type(t) is not bool]
        if k<=0 if lower else k>=len(L):return
        if k>len(L) if lower else k<0:cl(guard);return
        for q in (CardEnc.atleast if lower else CardEnc.atmost)(L,bound=k,vpool=p).clauses:cl([*guard,*q])
    for v in V:
        card([e(v,w) for w in V if w!=v],17,False)
    card(E.values(),210,True);card(E.values(),210,False)
    for h,G,U,g,regular in ((i,graphs[i],A,0,False),(j,graphs[j],B,12,True)):
        choices=[]
        for a,b in G.edges():
            if regular:
                if any(G.degree(v)+(U>>v&1)!=5 for v in (a,b)):continue
            elif U>>a&1 and U>>b&1:continue
            t=p.id();choices.append(t)
            for v in (a,b):
                for w in range(12):cl([-t,e(g+v,12-g+w)])
        cl(choices)
    for a,b in graphs[i].edges():
        if not(A>>a&1 and A>>b&1):continue
        for c,d in graphs[j].edges():
            if B>>c&1 and B>>d&1:
                cl([neg(e(u,12+v)) for u in (a,b) for v in (c,d)])
    # Density first on each entire side plus 1--3 selected outsiders
    # and on 10--11 members of that side plus z and 1--2 outsiders.
    for g in (0,12):
        S=tuple(range(g,g+12));T=tuple(v for v in V if v not in S)
        for r,s in ((12,1),(12,2),(12,3),(11,2),(10,3)):
            for part in combinations(S,r):
                for other in combinations(T,s):
                    if r<12 and 24 not in other:continue
                    n=r+s
                    card((e(u,v) for u,v in combinations(part+other,2)),(n-4)*(n-5)//2,True)
    def cert():
        with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
            timer=Timer(max(.01,deadline-monotonic()),s.interrupt);timer.start()
            try:ans=s.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            if ans is not False:return ("SAT-relax" if ans else "UNKNOWN"),0
            pf=s.get_proof()
        with Solver(name="m22",bootstrap_with=base) as ck:
            n=0
            for ln in pf:
                if ln.startswith("d"):continue
                q=list(map(int,ln.split()));assert q.pop()==0
                assert not ck.propagate(assumptions=[-u for u in q])[0]
                ck.add_clause(q);n+=1
            assert not ck.propagate()[0]
        return "RUP-UNSAT",n
    # Start with just the local density cuts above; do not claim the
    # stronger all-subset or exact common-side cuts unless actually run.
    return cert()

start=monotonic()
for case in leaves:
    if monotonic()-start>165:break
    print("density leaf",case,*solve(case,monotonic()+8),flush=True)
```
