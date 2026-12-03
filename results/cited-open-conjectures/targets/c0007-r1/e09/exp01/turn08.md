```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Examine the bottom edge of each T catalogue: (e(A),e(T))=(58,37)
# or (59,38). Use the actual A, not just its numbers of edges.
start = monotonic()
V = tuple(range(12))
P = tuple(combinations(V,2))
idx = {p:i+1 for i,p in enumerate(P)}
cs = [[idx[p] for p in combinations(K,2)] for K in combinations(V,3)]
for a,b,c,d,e,f in combinations(V,6):
    cs.append([-idx[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])
classes = defaultdict(list)
with Solver(name="g4",bootstrap_with=cs) as sol:
    while sol.solve():
        m = set(sol.get_model())
        blue = [p for p in P if idx[p] in m]
        G = nx.Graph()
        G.add_nodes_from(V)
        G.add_edges_from(blue)
        if not any(nx.is_isomorphic(G,H) for H in classes[len(blue)]):
            classes[len(blue)].append(G)
        sol.add_clause([-idx[p] if idx[p] in m else idx[p] for p in P])
print("unordered T blue types", {z:len(gs) for z,gs in classes.items()},flush=True)

# Check the claimed structural reduction exhaustively. An internal degree-5
# vertex of A has T as its red neighbourhood, by uniqueness. For a positive
# red degree d within C=A\T, the number h of blue neighbours in T is >=d+1.
@lru_cache(None)
def parts(k,s):
    if s<0:return ()
    if k==0:return ((),) if s==0 else ()
    return tuple((i,)+u for i in range(s+1) for u in parts(k-1,s-i))
atlas = [G for G in nx.graph_atlas_g() if len(G)==6]
def shapes(z):
    ans=set()
    for G in atlas:
        r=G.number_of_edges()
        if r==0 or any(len(K)>=4 for K in nx.find_cliques(G)):continue
        low=[G.degree(i)+1 if G.degree(i) else 0 for i in range(6)]
        for w in parts(6,6+r-sum(low)):
            h=[u+v for u,v in zip(low,w)]
            if max(h)>42-z:continue
            if any(h[i]+h[j]<7 for i,j in G.edges()):continue
            if any(sum(h[i] for i in S)<12 for S in combinations(range(6),3)
                   if all(G.has_edge(i,j) for i,j in combinations(S,2))):continue
            ans.add((r,tuple(sorted(h))))
    return sorted(ans)
for z in (37,38):
    print("e(T), feasible (#red C edges, sorted T-degrees)",z,shapes(z),flush=True)
    assert all(r==1 and h[:4]==(0,0,0,0) and sum(h)==7 for r,h in shapes(z))

# Thus C consists of a red pair u,v plus four vertices blue-complete to C
# and entirely red to T. The seven T neighbours of u,v must be distinct:
# their union covers every red edge in T, and T has no blue K6. Its
# five-vertex complement is a blue clique. Enumerate every such partition
# up to Aut(T), WITHOUT needing the unordered A to admit an AP6-free order.
cases=[]
for z in (37,38):
    for typ,T in enumerate(classes[z]):
        autos = list(nx.isomorphism.GraphMatcher(T,T).isomorphisms_iter())
        seen=set()
        count=0
        for K in combinations(V,5):
            if not all(T.has_edge(i,j) for i,j in combinations(K,2)):continue
            L=set(V)-set(K)
            for k in (2,3):
                if 7-k>42-z:continue
                for U in combinations(sorted(L),k):
                    U=frozenset(U); W=frozenset(L-U)
                    if (U,W) in seen:continue
                    seen.update((frozenset(f[i] for i in U),frozenset(f[i] for i in W))
                                for f in autos)
                    A=nx.Graph()
                    A.add_nodes_from(range(18))
                    A.add_edges_from(T.edges())
                    A.add_edges_from(p for p in combinations(range(12,18),2) if p!=(12,13))
                    A.add_edges_from((12,i) for i in U)
                    A.add_edges_from((13,i) for i in W)
                    assert A.number_of_edges()==z+21
                    cases.append((z,typ,tuple(sorted(U)),tuple(sorted(W)),A))
                    count+=1
        print("z,type, rooted A orbits",z,typ,count,flush=True)

class Form:
    def __init__(self):
        self.ids=IDPool()
        self.one=self.ids.id()
        self.cl=[[self.one]]
    def add(self,*xs):
        s=set(xs)
        if self.one in s or any(-i in s for i in s):return
        self.cl.append(sorted(s-{-self.one},key=abs))
    def card(self,xs,k,mode,guard=()):
        xs=list(xs)
        if mode=="le":return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if mode=="eq":
            self.card(xs,k,"ge",guard);self.card(xs,k,"le",guard);return
        k-=xs.count(self.one)
        xs=[x for x in xs if abs(x)!=self.one]
        if k<=0:return
        if k>len(xs):self.add(*guard);return
        if k==1:self.add(*guard,*xs);return
        if k==len(xs):
            for x in xs:self.add(*guard,x)
            return
        for c in CardEnc.atleast(xs,bound=k,vpool=self.ids,encoding=EncType.seqcounter).clauses:
            self.add(*guard,*c)
    def either(self,xs):
        v=list(xs)
        if self.one in v:return self.one
        v=list(dict.fromkeys(x for x in v if x!=-self.one))
        if not v:return -self.one
        if len(v)==1:return v[0]
        u=self.ids.id()
        self.add(-u,*v)
        for t in v:self.add(u,-t)
        return u
    def lex(self,X,Y):
        eq=self.one
        for a,b in zip(X,Y):
            self.add(-eq,-a,b)
            h=self.ids.id()
            self.add(-eq,-a,-b,h);self.add(-eq,a,b,h)
            eq=h

def build(A,budget):
    F=Form(); one=F.one
    W=tuple(range(18)); B=tuple(range(18,24)); x=24
    E={}
    for i,j in combinations(range(25),2):
        if j==x:v=one if i in B else -one
        elif j<18:v=one if A.has_edge(i,j) else -one
        else:v=F.ids.id()
        E[i,j]=v
    def edge(i,j):return E[min(i,j),max(i,j)]
    F.card([v for p,v in E.items() if abs(v)!=one],budget-6-A.number_of_edges(),"eq")
    # B labels are NOT an order here. Sort the six B-to-A columns, and
    # independently sort the four identical D-to-B rows (DoubleLex).
    # A lexicographically minimal incidence matrix in its orbit obeys both.
    for i,j in zip(B,B[1:]):
        F.lex([edge(v,i) for v in W],[edge(v,j) for v in W])
    for u,v in ((14,15),(15,16),(16,17)):
        F.lex([edge(u,i) for i in B],[edge(v,i) for i in B])
    for i in range(24):
        F.card([edge(i,j) for j in range(25) if i!=j],6,"ge")
    for i in B:
        F.card([edge(i,j) for j in V],42-A.subgraph(V).number_of_edges(),"le")

    # All red K5 and blue K6 clauses whose A-side is monochromatic.
    # x is red to A and blue to B; mixed obstructions involving x are
    # impossible unless they lie completely inside x+A or x+B.
    for red,k in ((True,5),(False,6)):
        for t in range(k+1):
            if t==k:continue  # A is checked below
            AA=[K for K in combinations(W,t)
                if all(A.has_edge(i,j)!=red for i,j in combinations(K,2))]
            for S in combinations(B,k-t):
                internal=[edge(i,j) for i,j in combinations(S,2)]
                for K in AA:
                    ls=internal+[edge(i,j) for i in S for j in K]
                    F.add(*(ls if red else [-h for h in ls]))
    for S in combinations(B,5):
        F.add(*(-edge(i,j) for i,j in combinations(S,2)))
    # Exact common-red-neighbour bounds, for every red pair/triple in B.
    for k,cap in ((2,12),(3,5),(4,0)):
        for S in combinations(B,k):
            guard=[edge(i,j) for i,j in combinations(S,2)]
            other=[j for j in range(24) if j not in S]
            miss=[F.either(edge(i,j) for i in S) for j in other]
            F.card(miss,len(other)-cap,"ge",guard)
            if k==2:
                # A common red 12-set inside A must be T; otherwise
                # at least seven distinct A vertices are covered in blue.
                hasT=F.either(miss[:12])
                F.card(miss[:18],7,"ge",guard+[-hasT])
    # Red pairs/triples using one B vertex and an A clique have only
    # 6 variable B-side vertices, and a known list of common red A-neighbours.
    for i in B:
        for t,cap in ((1,12),(2,5)):
            for K in combinations(W,t):
                if any(A.has_edge(u,v) for u,v in combinations(K,2)):continue
                possible=[v for v in W if v not in K and all(not A.has_edge(u,v) for u in K)]
                others=[j for j in B if j!=i]
                miss=[edge(i,v) for v in possible]+[
                    F.either([edge(i,j)]+[edge(v,j) for v in K]) for j in others]
                F.card(miss,len(miss)-cap,"ge",[edge(i,v) for v in K])
    return F,E

def rup(cs,proof):
    with Solver(name="m22",bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        n=0
        for line in proof:
            if line.startswith("d"):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-i for i in c])[0],("not RUP",n)
            n+=1
            if not c:return n
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return n

def test(A,b):
    # A with a blue K6 or red K4 is not an allowed root in the first place.
    if nx.algorithms.clique.graph_clique_number(A)>=6 if hasattr(nx.algorithms.clique,"graph_clique_number") else max(map(len,nx.find_cliques(A)))>=6:
        return "root blue K6",0
    assert max(map(len,nx.find_cliques(nx.complement(A))))<=3
    F,E=build(A,b)
    with Solver(name="g4",bootstrap_with=F.cl,with_proof=True) as sol:
        sol.conf_budget(6000)
        timer=Timer(2,sol.interrupt);timer.start()
        try:ans=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "UNKNOWN",0
        if ans:return "unordered-SAT",0
        return "RUP",rup(F.cl,sol.get_proof())

# Interleave budgets and T types; do not identify a relaxed SAT result
# with a pointer assignment. No exclusion depends on a timeout.
groups=defaultdict(list)
for item in cases:groups[item[:2]].append(item)
results=Counter(); steps=Counter()
for j in range(max(map(len,groups.values()))):
    for key,items in sorted(groups.items()):
        if j>=len(items):continue
        z,typ,U,W,A=items[j]
        for budget in (90,89):
            if monotonic()-start>235:break
            ans,n=test(A,budget)
            results[budget,z,typ,ans]+=1
            steps[budget,z,typ]+=n
        if monotonic()-start>235:break
    if monotonic()-start>235:break
    if j in (0,2,9):
        print("completed orbit index",j,"elapsed",round(monotonic()-start,1),flush=True)
print("root-extension results",sorted(results.items()),flush=True)
print("checked RUP additions",sorted(steps.items()),flush=True)
```
