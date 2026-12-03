```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Target the complete (89, first degree-six vertex = 25) branch.
# Turns 3-4 leave only e(A)=58 here and force a tight red pair in B.
# Also test the identical rooted family at 90. Fix BOTH unordered sides
# of the cut before SAT; only the 6-by-18 incidence matrix is unknown.
start=monotonic()
V=tuple(range(12))
P=tuple(combinations(V,2))
idx={p:i+1 for i,p in enumerate(P)}
cs=[[idx[p] for p in combinations(K,2)] for K in combinations(V,3)]
for a,b,c,d,e,f in combinations(V,6):
    cs.append([-idx[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])
cs+=CardEnc.equals(list(idx.values()),bound=37,top_id=66,encoding=EncType.seqcounter).clauses
with Solver(name="g4",bootstrap_with=cs) as sol:
    assert sol.solve()
    model=set(sol.get_model())
T=nx.Graph()
T.add_nodes_from(V)
T.add_edges_from(p for p in P if idx[p] in model)
print("37-edge T representative (blue lex mask)",hex(sum(1<<(idx[p]-1) for p in T.edges())),flush=True)

def acliques(A,k,blue):
    if k==0:return [()]
    if k==1:return [(v,) for v in A]
    return [K for K in combinations(A,k) if all(A.has_edge(*p)==blue for p in combinations(K,2))]

# At 58, uniqueness of T, its size spectrum and the C-profile computation
# leave a single red pair u,v in C. The other four vertices D are blue to
# all of C and red to all of T. Seven distinct vertices of T see u or v.
autos=list(nx.isomorphism.GraphMatcher(T,T).isomorphisms_iter())
seen=set(); roots=[]; root_excl=0
for K in acliques(T,5,True):
    L=set(V)-set(K)
    for k in (2,3):
        for U in combinations(sorted(L),k):
            U=frozenset(U); W=frozenset(L-U)
            if (U,W) in seen:continue
            seen.update((frozenset(f[i] for i in U),frozenset(f[i] for i in W)) for f in autos)
            A=nx.Graph()
            A.add_nodes_from(range(18))
            A.add_edges_from(T.edges())
            A.add_edges_from(p for p in combinations(range(12,18),2) if p!=(12,13))
            A.add_edges_from((12,i) for i in U)
            A.add_edges_from((13,i) for i in W)
            if max(map(len,nx.find_cliques(A)))>=6:
                root_excl+=1
                continue
            assert max(map(len,nx.find_cliques(nx.complement(A))))==3
            # Only these fixed-side cliques can participate in mixed
            # monochromatic obstructions; cache once for both budgets.
            Ks={(color,l):acliques(A,l,color) for color in (False,True)
                for l in range(1,6 if color else 4)}
            roots.append((A,Ks,U,W))
assert len(roots)+root_excl==28
print("A roots:",len(roots),"remaining,",root_excl,"have an explicit blue K6",flush=True)

@lru_cache(None)
def parts(k,n):
    if n<0:return ()
    if k==0:return ((),) if n==0 else ()
    return tuple((i,)+u for i in range(n+1) for u in parts(k-1,n-i))

B=tuple(range(6)); PB=tuple(combinations(B,2))
def bprofiles(budget):
    q=budget-6-58
    out=[]
    for G in nx.graph_atlas_g():
        if len(G)!=6:continue
        r=G.number_of_edges()
        if not 3<=r<=q-21:continue
        # Here G is RED on B. A blue K5 extends by x to a blue K6.
        if max(map(len,nx.find_cliques(G)))>=5 or max(map(len,nx.find_cliques(nx.complement(G))))>=5:continue
        def okorder(perm):
            for a,b,c,d,e,f in combinations((*perm,6),6):
                if not any(G.has_edge(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)) if j!=6 and i!=6):
                    return False
            return True
        if not any(okorder(perm) for perm in permutations(B)):continue
        autos=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        seen=set()
        for z in parts(6,q-21-r):
            t=tuple(G.degree(i)+1+z[i] for i in B)  # all B precede x
            if t in seen:continue
            seen.update(tuple(t[f[i]] for i in B) for f in autos)
            valid=True
            for k,cap in ((2,12),(3,5),(4,0)):
                for S in acliques(G,k,True):
                    common=sum(all(G.has_edge(i,j) for i in S) for j in B if j not in S)
                    if sum(t[i] for i in S)<18+common-cap:valid=False
            if not valid:continue
            for k in range(1,7):
                for S in combinations(B,k):
                    if 58+sum(t[i] for i in S)+sum(not G.has_edge(i,j) for i,j in combinations(S,2))>62+4*k-max(0,k-4):
                        valid=False
            if not valid:continue
            tight=[(i,j) for i,j in G.edges() if t[i]+t[j]==6]
            assert tight, ("uncovered non-tight profile",budget,t,list(G.edges()))
            out.append((G,t,tight))
    return out

class Form:
    def __init__(self):
        self.ids=IDPool()
        self.cl=[]
    def card(self,xs,k,mode,guard=()):
        xs=list(xs)
        if mode=="le":return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if mode=="eq":
            self.card(xs,k,"ge",guard);self.card(xs,k,"le",guard);return
        if k<=0:return
        if k>len(xs):self.cl.append(list(guard));return
        if k==1:self.cl.append(list(guard)+xs);return
        if k==len(xs):
            self.cl.extend(list(guard)+[x] for x in xs)
            return
        self.cl.extend(list(guard)+c for c in CardEnc.atleast(xs,bound=k,vpool=self.ids,
                       encoding=EncType.seqcounter).clauses)
    def either(self,xs):
        xs=list(xs)
        if len(xs)==1:return xs[0]
        u=self.ids.id()
        self.cl.append([-u]+xs)
        self.cl.extend([u,-h] for h in xs)
        return u
    def lex(self,X,Y):
        prev=None
        for a,b in zip(X,Y):
            pre=[] if prev is None else [-prev]
            self.cl.append(pre+[-a,b])
            h=self.ids.id()
            self.cl.extend([pre+[a,b,h],pre+[-a,-b,h]])
            prev=h

def build(root,profile):
    A,Ks,_,_=root
    G,t,tight=profile
    F=Form(); W=tuple(range(18))
    E={(i,j):F.ids.id() for i in B for j in W}
    for i in B:
        F.card([E[i,v] for v in W],t[i],"eq")
        F.card([E[i,v] for v in V],5,"le")
    for v in W:
        F.card([E[i,v] for i in B],7-A.degree(v),"ge")
    for i,j in tight:
        for v in V:F.cl.extend([[-E[i,v]],[-E[j,v]]])
        for v in range(12,18):
            F.cl.extend([[E[i,v],E[j,v]],[-E[i,v],-E[j,v]]])
    # Free permutations only of D (identical full rooted A-neighbourhoods).
    for v in range(14,17):
        F.lex([E[i,v] for i in B],[E[i,v+1] for i in B])
    for red,size in ((True,5),(False,6)):
        for k in range(1,size):
            l=size-k
            AK=Ks.get((not red,l),())
            if not AK:continue
            for S in acliques(G,k,red):
                F.cl.extend([E[i,v] if red else -E[i,v] for i in S for v in K] for K in AK)
    # Cap all common red neighbourhoods of a red pair or triangle,
    # including pairs/triangles wholly inside A: these were missing in
    # the previous anonymous-B relaxation. x is common-red iff S subset A.
    for k,cap in ((2,12),(3,5)):
        for j in range(k+1):
            l=k-j
            Asets=Ks[False,l] if l else [()]
            for S in acliques(G,j,True):
                cb=[i for i in B if i not in S and all(G.has_edge(i,h) for h in S)]
                for K in Asets:
                    ca=[v for v in W if v not in K and all(not A.has_edge(v,u) for u in K)]
                    need=len(ca)+len(cb)+int(not S)-cap
                    if need<=0:continue
                    ls=([F.either(E[i,v] for i in S) for v in ca] if S else [])
                    if K:ls += [F.either(E[i,v] for v in K) for i in cb]
                    F.card(ls,need,"ge",[E[i,v] for i in S for v in K])
    return F,E

def rup(cs,proof):
    with Solver(name="m22",bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        steps=0
        for line in proof:
            if line.startswith("d"):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",steps)
            steps+=1
            if not c:return steps
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return steps

def test(root,prof):
    F,E=build(root,prof)
    with Solver(name="g4",bootstrap_with=F.cl,with_proof=True) as sol:
        sol.conf_budget(5000)
        timer=Timer(1.7,sol.interrupt);timer.start()
        try:ans=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "UNKNOWN",0
        if not ans:return "RUP",rup(F.cl,sol.get_proof())
        m=set(sol.get_model())
        A,_,_,_=root; G,t,_=prof
        # Exact unordered relaxed model, not an ordered SAT certificate.
        full=nx.Graph();full.add_nodes_from(range(25));full.add_edges_from(A.edges())
        full.add_edges_from((18+i,v) for (i,v),h in E.items() if h in m)
        full.add_edges_from((18+i,18+j) for i,j in PB if not G.has_edge(i,j))
        full.add_edges_from((18+i,24) for i in B)
        assert max(map(len,nx.find_cliques(full)))<6 and max(map(len,nx.find_cliques(nx.complement(full))))<5
        assert min(full.degree(v) for v in range(24))>=7
        return "unordered-SAT",hex(sum(1<<k for k,p in enumerate(combinations(range(25),2)) if full.has_edge(*p)))

profs={b:bprofiles(b) for b in (90,89)}
for b,ps in profs.items():
    print("budget",b,"B-profile count",len(ps),"profile x root branches",len(ps)*len(roots),flush=True)
counts=Counter();steps=Counter();first={}
# Fair interleaving of budgets. In particular do not consume the whole run
# on the larger 90-budget profile list before reaching the 89-budget case.
for n in range(len(roots)*max(map(len,profs.values()))):
    for b in (90,89):
        j,k=divmod(n,len(roots))
        if j>=len(profs[b]):continue
        ans,cert=test(roots[k],profs[b][j])
        counts[b,ans]+=1
        if ans=="RUP":steps[b]+=cert
        if ans=="unordered-SAT" and b not in first:
            first[b]=cert
            print("first UNORDERED blue mask for",b,cert,"(order still untested)",flush=True)
    if monotonic()-start>235:break
print("results",sorted(counts.items()),"RUP additions",dict(steps),flush=True)
print("not attempted",{b:len(ps)*len(roots)-sum(v for (bb,_),v in counts.items() if bb==b)
                       for b,ps in profs.items()},"elapsed",round(monotonic()-start,1),flush=True)
```
