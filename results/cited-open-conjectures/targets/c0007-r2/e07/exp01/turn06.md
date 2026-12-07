```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# A 12-side of ANY regular red pair contains a red edge whose two
# endpoints are regular: >=7 regular vertices remain and alpha(W)<=5.
# Consequently it suffices to exclude h>=3 for pairs IN regular K4s.
# Root the five unordered 12-side classes at the other two K4 vertices.
bits=(1,2,4,8)
maps=[tuple(sum(p[i] for i in range(4) if m&(1<<i)) for m in range(16)) for p in permutations(bits)]
orbit=set()
for t in (5,6,7):
    for D in combinations_with_replacement([m for m in range(1,16) if m.bit_count()>1],t):
        if sum(m.bit_count()-1 for m in D)!=7: continue
        s=tuple(7-sum(bool(m&b) for m in D) for b in bits)
        if min(s)<0 or max(s)>4 or sum(s)+t!=21: continue
        seq=D+tuple(b for b,c in zip(bits,s) for _ in range(c))
        orbit.add((tuple(sorted(s,reverse=True)),min(tuple(sorted(p[m] for m in seq)) for p in maps)))
Ts=sorted(orbit,key=lambda v:(tuple(-i for i in v[0]),v[1]))
R=[0x55295ebbc1a0570,0x55295ebbc1e0570,0x55295ebbc1e0470,0x24c607cfae1c01f0,0x5aa8aaafc156780]
import networkx as nx
graphs=[]
for m in R:
    G=nx.Graph()
    G.add_nodes_from(range(12))
    G.add_edges_from(q for j,q in enumerate(combinations(range(12),2)) if m>>j&1)
    autom=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    graphs.append((G,autom))

def branch(seq):
    pairs=list(combinations(range(4),2))
    h={q:sum((m>>q[0]&1) and (m>>q[1]&1) for m in seq) for q in pairs}
    a,b=max(pairs,key=h.get)
    if h[a,b]!=3: return h[a,b],[]
    c,d=sorted(set(range(4))-{a,b})
    W=[c,d]+[x for x,m in enumerate(seq,4) if not (m&((1<<a)|(1<<b)))]
    assert len(W)==12
    out=[]
    for j,(G,aut) in enumerate(graphs):
        for x,y in ((x,y) for x in G for y in G[x]):
            if (x,y)!=min((p[x],p[y]) for p in aut): continue
            slots={m:[v for v in W[2:] if seq[v-4]==m] for m in (1<<c,1<<d,(1<<c)|(1<<d))}
            image={c:x,d:y}
            for m,S in slots.items():
                L=[z for z in G if z not in (x,y) and
                   ((int(z not in G[x])<<c)|(int(z not in G[y])<<d))==m]
                if len(L)!=len(S): break
                image.update(zip(S,L))
            else:
                out.append((j,(x,y),{tuple(sorted((u,v))):G.has_edge(image[u],image[v])
                                        for u,v in combinations(W,2)}))
    return 3,out

def instance(seq,fixed):
    p=IDPool()
    V=range(25)
    P=list(combinations(V,2))
    E={}
    for a,b in P:
        if b<4: u=True
        elif a<4: u=not bool(seq[b-4]&(1<<a))
        elif seq[a-4]==seq[b-4] and seq[a-4].bit_count()==1: u=False
        elif (a,b) in fixed: u=fixed[a,b]
        else: u=p.id()
        if (a,b) in fixed: assert type(u) is bool and u==fixed[a,b]
        E[a,b]=u
    def e(a,b): return E[min(a,b),max(a,b)]
    def neg(t): return not t if type(t) is bool else -t
    base=[]
    def cl(c):
        q=[]
        for u in c:
            if u is True: return
            if u is not False: q.append(u)
        base.append(q)
    def card(L,k,lower=False,guard=()):
        if any(u is True for u in guard): return
        L=list(L)
        k-=sum(u is True for u in L)
        q=[u for u in L if type(u) is not bool]
        if (k<=0 if lower else k>=len(q)): return
        if (k>len(q) if lower else k<0): cl(guard); return
        for cc in (CardEnc.atleast if lower else CardEnc.atmost)(q,bound=k,vpool=p).clauses: cl([*guard,*cc])
    Ds=[]
    for a in V:
        ds=[] if a<4 else [p.id() for _ in range(5)]
        Ds.append(ds)
        for u,v in zip(ds,ds[1:]): base.append([-v,u])
        L=ds+[e(a,b) for b in V if b!=a]
        card(L,17)
        card(L,17,True)
    D=sum(Ds,[])
    card(D,5); card(D,5,True)
    # Within every wholly fixed red clique of size 2,3,4, respectively,
    # at most 12,5,0 vertices see the entire clique. Additionally for a
    # fixed 12-side, e(complement)>=36 forces D(W)>=30-e(W).
    for k,cap in ((2,12),(3,5),(4,0)):
        for S in combinations(V,k):
            if not all(E[q] is True for q in combinations(S,2)): continue
            J=[]; known=[]
            for v in V:
                if v in S: continue
                z=[e(v,a) for a in S]
                if any(t is False for t in z): continue
                z=[t for t in z if type(t) is not bool]
                if not z: known.append(v); J.append(True)
                elif len(z)==1: J+=z
                else:
                    t=p.id(); J.append(t)
                    base.append([t]+[-u for u in z])
            card(J,cap)
            if k==2 and len(known)==12 and all(type(E[q]) is bool for q in combinations(known,2)):
                card([u for a in known for u in Ds[a]],30-sum(E[q] for q in combinations(known,2)),True)
    # Root-specific bounds for a red edge or triangle containing a
    # variable edge: count just the known common side of the fixed roots.
    for k,cap in ((1,12),(2,5)):
        for S in combinations(range(4),k):
            W=[v for v in V if v not in S and all(e(v,a) is True for a in S)]
            for v in W: card([e(v,w) for w in W if v!=w],cap)
    # Generate only nontrivial forbidden monochromatic clique clauses.
    def grow(S,cand,k,r):
        for i,v in enumerate(cand):
            if len(cand)-i<k: break
            if k==1:
                cl((neg(E[q]) if r else E[q]) for q in combinations(S+(v,),2))
            else:
                grow(S+(v,),[w for w in cand[i+1:] if e(v,w) is not (False if r else True)],k-1,r)
    grow((),list(V),5,True); grow((),list(V),6,False)
    # Break only symmetries that preserve all fixed edges. Sort the
    # outside columns of otherwise interchangeable mask-class vertices.
    Wfixed=set(v for q in fixed for v in q)
    for m in set(seq):
        grp=[v for v in range(4,25) if seq[v-4]==m and v not in Wfixed]
        for a,b in zip(grp,grp[1:]):
            eq=True
            for v in V:
                if v in grp: continue
                u,z=e(a,v),e(b,v)
                if type(u) is bool or type(z) is bool: continue
                cl([neg(eq),-u,z])
                t=p.id()
                cl([neg(eq),u,z,t]); cl([neg(eq),-u,-z,t])
                eq=t
    return base

def solve(base,secs):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(secs,s.interrupt); clock.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: clock.cancel(); clock.join()
        if ans is not False: return ("SAT-relax" if ans else "UNKNOWN",s.accum_stats()["conflicts"])
        proof=s.get_proof()
    with Solver(name="m22",bootstrap_with=base) as check:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            q=list(map(int,line.split())); assert q.pop()==0
            assert not check.propagate(assumptions=[-u for u in q])[0]
            check.add_clause(q); n+=1
        assert not check.propagate()[0]
    return "RUP-UNSAT",n

bs=[]
for i,(_,seq) in enumerate(Ts):
    h,B=branch(seq)
    if h>=3:
        print("template",i,"max h",h,"rooted 12-side counts",sorted(Counter(j for j,_,_ in B).items()),flush=True)
        bs.extend((i,j,xy,fixed) for j,xy,fixed in B)
print("total rooted leaves",len(bs),flush=True)
start=monotonic()
for i,j,xy,fixed in bs:
    if monotonic()-start>255:
        print("time cutoff before",i,j,xy);break
    base=instance(Ts[i][1],fixed)
    print(i,j,xy,*solve(base,3),flush=True)
```
