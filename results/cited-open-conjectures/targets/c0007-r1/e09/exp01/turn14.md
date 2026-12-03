```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Budget 89, no red-triangle-free 12-set, exactly three cliques of
# degree-six vertices. Retain the actual frontier incidences, not just
# their sizes. Every vertex outside the three frontiers is blue to every
# other such vertex and every partial-frontier vertex: a red pair would
# extend by one red representative from each of the three low cliques.
start=monotonic()
B=tuple(range(6))
def key(i,j):return min(i,j),max(i,j)
def ap(S):
    a,b,c,d,e,f=S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
@lru_cache(None)
def parts(k,n):
    if n<0:return ()
    if k==0:return ((),) if not n else ()
    return tuple((i,)+u for i in range(n+1) for u in parts(k-1,n-i))

rows={h:set() for h in (3,4,5)}
local=Counter()
for G in nx.graph_atlas_g():
    if len(G)!=6:continue
    r=G.number_of_edges()
    if not 3<=r<=10:continue
    if any(len(K)>=5 for H in (G,nx.complement(G)) for K in nx.find_cliques(H)):continue
    for z in parts(6,10-r):
        low=tuple(i for i in B if not z[i])
        h=1+len(low)
        if h not in rows or any(G.has_edge(i,j) for i,j in combinations(low,2)):continue
        t=[G.degree(i)+z[i] for i in B]
        if any(1+sum(not G.has_edge(i,k) and not G.has_edge(j,k) for k in B if k not in (i,j))
               >z[i]+z[j] for i,j in G.edges()):continue
        ok=True
        for k in range(1,7):
            for S in combinations(B,k):
                e=sum(not G.has_edge(*p) for p in combinations(S,2))
                if 58+sum(t[i] for i in S)+e>62+4*k-max(0,k-4):ok=False
                if not e and 2<=k<=4:
                    cm=sum(all(G.has_edge(i,j) for i in S) for j in B if j not in S)
                    if sum(t[i] for i in S)<18+cm-{2:11,3:5,4:0}[k]:ok=False
        if not ok:continue
        if not any(all(any(G.has_edge(i,j) for i,j in ap(S) if 6 not in (i,j))
                       for S in combinations(pi,6)) for pi in permutations(range(7))):continue
        high=[i for i in B if z[i]]
        for perm in permutations(low):
            row=tuple(sorted((1+sum(1<<(j+1) for j,v in enumerate(perm) if not G.has_edge(i,v)),z[i])
                             for i in high))
            rows[h].add(row)
        local[h]+=1

def fronts(h):
    # Glue the rooted rows by exact equality of the multisets seen by
    # both roots. Canonicalize ONLY under permutations of this low clique.
    perms=list(permutations(range(h)))
    maps=[[sum(1<<p[j] for j in range(h) if m>>j&1) for m in range(1<<h)] for p in perms]
    ds=[]
    for i in range(h):
        opts=set()
        for row in rows[h]:
            vals=[]
            for m,z in row:
                if i and bool(m&1)!=bool(m&(1<<i)):m^=1|(1<<i)
                vals.append((m,z))
            opts.add(tuple(sorted(vals)))
        ds.append([Counter(o) for o in opts])
    ans=set()
    @lru_cache(None)
    def visit(i,items):
        union=dict(items)
        if i==h:
            flat=[u for u,n in items for _ in range(n)]
            canon=min(tuple(sorted((masks[m],z) for m,z in flat)) for masks in maps)
            ans.add(canon)
            return
        want={u:n for u,n in items if u[0]&(1<<i)}
        for row in ds[i]:
            if {u:n for u,n in row.items() if u[0]&((1<<i)-1)}!=want:continue
            nxt=union.copy();nxt.update(row)
            visit(i+1,tuple(sorted(nxt.items())))
    visit(0,())
    return sorted(ans)

front={h:fronts(h) for h in rows}
print("89, no T: number of whole-clique incidence types", {h:len(a) for h,a in front.items()},flush=True)

class Form:
    def __init__(self):
        self.ids=IDPool()
        self.one=self.ids.id()
        self.cs=[[self.one]]
        self.cache={}
    def add(self,*lits):
        s=set(lits)
        if self.one in s or any(-i in s for i in s):return
        self.cs.append(sorted(s-{-self.one},key=abs))
    def card(self,xs,k,mode,guard=()):
        guard=list(guard)
        if self.one in guard:return
        guard=[u for u in guard if u!=-self.one]
        xs=list(xs)
        if mode=="le":return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if mode=="eq":
            self.card(xs,k,"ge",guard);self.card(xs,k,"le",guard);return
        k-=xs.count(self.one)
        xs=[u for u in xs if abs(u)!=self.one]
        if k<=0:return
        if k>len(xs):self.add(*guard);return
        if k==1:self.add(*guard,*xs);return
        if k==len(xs):
            for u in xs:self.add(*guard,u)
            return
        self.cs.extend(guard+c for c in CardEnc.atleast(xs,bound=k,vpool=self.ids,
                       encoding=EncType.seqcounter).clauses)
    def either(self,xs):
        v=set(xs)
        if self.one in v:return self.one
        v.discard(-self.one)
        if not v:return -self.one
        if len(v)==1:return v.pop()
        k=tuple(sorted(v))
        if k not in self.cache:
            u=self.ids.id();self.cache[k]=u;self.add(-u,*v)
            for x in v:self.add(u,-x)
        return self.cache[k]

def build(groups):
    F=Form();one=F.one
    W=tuple(range(25))
    low=[];frontier=[];icl=[];n=0;z={};masks={}
    for h,fr in groups:
        L=tuple(range(n,n+h));n+=h
        K=tuple(range(n,n+len(fr)));n+=len(fr)
        icl.append(L);low+=L;frontier+=K
        for v,(mask,d) in zip(K,fr):
            masks[v]={L[j] for j in range(h) if mask>>j&1};z[v]=d
    free=tuple(range(n,25))
    for v in free:masks[v]=set()
    high=tuple(frontier)+free
    E={}
    for i,j in combinations(W,2):
        if i in low and j in low:v=one if any(i in L and j in L for L in icl) else -one
        elif i in low:v=one if i in masks[j] else -one
        elif j in low:v=one if j in masks[i] else -one
        else:v=F.ids.id()
        E[i,j]=v
    def edge(i,j):return E[key(i,j)]
    F.card(E.values(),89,"eq")
    for v in frontier:F.card([edge(v,j) for j in W if j!=v],6+z[v],"eq")
    for v in free:F.card([edge(v,j) for j in W if j!=v],7,"ge")
    for i,j in combinations(high,2):
        if not any(set(L)<=masks[i]|masks[j] for L in icl):F.add(edge(i,j))
    # Every low vertex has exactly 58 edges in its 18 red neighbours.
    # A red pair has <=11 common red neighbours in the no-T branch; a
    # red triple has <=5. Include every such bound with a low vertex.
    for i in low:
        A=tuple(v for v in W if i!=v and edge(i,v)==-one)
        assert len(A)==18
        F.card([edge(*p) for p in combinations(A,2)],58,"eq")
        for j in A:
            F.card([edge(j,v) for v in A if v!=j],6,"ge")
        for j,k in combinations(A,2):
            F.card([F.either((edge(j,v),edge(k,v))) for v in A if v not in (j,k)],
                   11,"ge",[edge(j,k)])
        # A is red-K4-free; only add clauses not already tautological.
        for S in combinations(A,4):F.add(*(edge(*p) for p in combinations(S,2)))
    # All-red K5s entirely in high and blue K6s with any low/high split.
    for S in combinations(high,5):F.add(*(edge(*p) for p in combinations(S,2)))
    for k in range(7):
        lowsets=[()] if not k else [S for L in icl for S in combinations(L,k)]
        for S in lowsets:
            common=[v for v in high if set(S)<=masks[v]]
            for H in combinations(common,6-k):F.add(*(-edge(*p) for p in combinations(H,2)))
    return F,E

def rup(cs,proof):
    with Solver(name="m22",bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        n=0
        for line in proof:
            if line.startswith("d"):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",n)
            n+=1
            if not c:return n
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return n

def classify(groups):
    F,E=build(groups)
    with Solver(name="g4",bootstrap_with=F.cs,with_proof=True) as sol:
        sol.conf_budget(18000)
        timer=Timer(3,sol.interrupt);timer.start()
        try:ans=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "UNKNOWN",0
        if not ans:return "RUP",rup(F.cs,sol.get_proof())
        m=set(sol.get_model())
        blue={p for p,v in E.items() if v in m}
        assert len(blue)==89
        return "unordered-only",hex(sum(1<<k for k,p in enumerate(E) if p in blue))

pool=[(h,g) for h,fs in front.items() for g in fs]
cases=[]
for groups in combinations_with_replacement(pool,3):
    low=sum(h for h,g in groups);f=sum(len(g) for h,g in groups)
    free=25-low-f
    extra=178-175+low-sum(z-1 for h,g in groups for m,z in g)
    if not 0<=free<=5 or extra<0 or (free==0 and extra):continue
    cases.append(groups)
print("global incidence cases by low-clique sizes",dict(Counter(tuple(h for h,g in c) for c in cases)),flush=True)
results=Counter();steps=Counter();first={}
for c in cases:
    hs=tuple(h for h,g in c)
    if monotonic()-start>235:
        results[hs,"not attempted"]+=1
        continue
    ans,val=classify(c)
    results[hs,ans]+=1
    if ans=="RUP":steps[hs]+=val
    if ans=="unordered-only" and hs not in first:
        first[hs]=val
        print("unordered survivor",hs,val,flush=True)
print("89 no-T, three-low-clique outcomes",sorted(results.items()),flush=True)
print("checked RUP additions",sorted(steps.items()),"elapsed",round(monotonic()-start,1),flush=True)
```
