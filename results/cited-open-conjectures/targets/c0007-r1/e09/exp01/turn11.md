```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# The remaining q=26,s=6 slice is exactly (budget,e(A))=(90,58).
# Project to Y=B+C+x, but keep a single shared order for all its six-sets.
# First impose x last, then drop that assumption if the smaller case closes.
start=monotonic()
B=tuple(range(6)); C=tuple(range(6,12)); Y=tuple(range(13)); x=12
def path(S):
    a,b,c,d,e,f=S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def key(i,j):return (min(i,j),max(i,j))

@lru_cache(None)
def parts(k,n):
    if n<0:return ()
    if k==0:return ((),) if n==0 else ()
    return tuple((i,)+u for i in range(n+1) for u in parts(k-1,n-i))

def profiles():
    out=[]
    for G in nx.graph_atlas_g():
        if len(G)!=6:continue
        r=G.number_of_edges()
        if not 3<=r<=5:continue
        if any(len(K)>=5 for H in (G,nx.complement(G)) for K in nx.find_cliques(H)):continue
        if not any(all(any(G.has_edge(i,j) for i,j in path(S) if 6 not in (i,j))
                       for S in combinations(p+(6,),6)) for p in permutations(B)):continue
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        seen=set()
        for z in parts(6,5-r):
            t=tuple(G.degree(i)+1+z[i] for i in B)
            if t in seen:continue
            seen.update(tuple(t[f[i]] for i in B) for f in aut)
            ok=True
            for k in range(1,7):
                for K in combinations(B,k):
                    blue=sum(not G.has_edge(*p) for p in combinations(K,2))
                    if 58+sum(t[i] for i in K)+blue>62+4*k-max(0,k-4):ok=False
                    if not blue and 2<=k<=4:
                        cm=sum(all(G.has_edge(i,j) for i in K) for j in B if j not in K)
                        if sum(t[i] for i in K)<18+cm-{2:12,3:5,4:0}[k]:ok=False
            if ok:
                tight=[(i,j) for i,j in G.edges() if t[i]+t[j]==6]
                assert tight
                out.append((G,t,tight))
    return out

class CNF:
    def __init__(self):
        self.ids=IDPool()
        self.one=self.ids.id()
        self.cs=[[self.one]]
        self.cache={}
    def add(self,*xs):
        s=set(xs)
        if self.one in s or any(-i in s for i in s):return
        self.cs.append(sorted(s-{-self.one},key=abs))
    def card(self,xs,k,mode,guard=()):
        if self.one in guard:return
        guard=tuple(i for i in guard if i!=-self.one)
        xs=list(xs)
        if mode=="le":return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if mode=="eq":
            self.card(xs,k,"ge",guard);self.card(xs,k,"le",guard);return
        k-=xs.count(self.one)
        xs=[v for v in xs if abs(v)!=self.one]
        if k<=0:return
        if k>len(xs):self.add(*guard);return
        if k==1:self.add(*guard,*xs);return
        if k==len(xs):
            for v in xs:self.add(*guard,v)
            return
        self.cs.extend(list(guard)+c for c in CardEnc.atleast(xs,bound=k,vpool=self.ids,
                       encoding=EncType.seqcounter).clauses)
    def either(self,xs):
        v=set(xs)
        if self.one in v:return self.one
        v.discard(-self.one)
        if not v:return -self.one
        if len(v)==1:return v.pop()
        k=tuple(sorted(v))
        if k not in self.cache:
            u=self.ids.id();self.cache[k]=u
            self.add(-u,*v)
            for h in v:self.add(u,-h)
        return self.cache[k]

def build(profile,split,last):
    G,t,tight=profile
    F=CNF();one=F.one
    P=tuple(combinations(Y,2));E={};L={p:F.ids.id() for p in P}
    def lt(i,j):return L[i,j] if i<j else -L[j,i]
    for i,j in P:
        if j==x:v=one if i in B else -one
        elif j in B:v=-one if G.has_edge(i,j) else one
        elif i in C:v=-one if (i,j)==(6,7) else one
        else:v=F.ids.id()
        E[i,j]=v
    def edge(i,j):return E[key(i,j)]
    for i,j,k in combinations(Y,3):
        F.add(-lt(i,j),-lt(j,k),lt(i,k));F.add(lt(i,j),lt(j,k),-lt(i,k))
    for i in (Y[:-1] if last else B):F.add(lt(i,x))
    for i in (8,9,10):F.add(lt(i,i+1)) # interchangeable zero-T-neighbour C vertices
    if last:
        # Saturation at 90 forces vertex 24 blue to vertex 25.
        # Therefore the last Y-vertex before x lies in B.
        for j in C:F.add(*(lt(j,i) for i in B))
    W={x:[]}
    for i in B:
        W[i]=[F.ids.id() for _ in range(min(5,t[i]))]
        for a,b in zip(W[i],W[i][1:]):F.add(a,-b)
        F.card(W[i]+[edge(i,j) for j in C],t[i],"eq")
    W.update({i:[one]*h for i,h in zip(C,(split,7-split,0,0,0,0))})
    for i,j in tight:
        for u in W[i]+W[j]:F.add(-u)
        for v in C:
            F.add(edge(i,v),edge(j,v));F.add(-edge(i,v),-edge(j,v))
    for v in C:
        ds=W[v]+[edge(v,j) for j in Y if v!=j]
        F.card(ds,6,"ge")
        F.card(ds,7,"ge",[-lt(v,x)])
    F.card(E.values(),42,"le")
    # Any triangle-free red 12-set contained in A is T. For a red B
    # pair that sees anything in T, at least seven A vertices see it in blue.
    for i,j in G.edges():
        miss=[F.either((edge(i,v),edge(j,v))) for v in C]
        anyT=F.either(W[i]+W[j])
        F.card(miss+W[i]+W[j],7,"ge",[-anyT])
    # In a red clique S of Y, at least 12-sum w_i vertices of T are
    # common red neighbours. Add the EXACT common-red count in Y.
    for k,cap in ((2,12),(3,5),(4,0),(5,-1)):
        for S in combinations(Y,k):
            guard=[edge(*p) for p in combinations(S,2)]
            if one in guard:continue
            if k==5:F.add(*guard);continue
            miss=[F.either(edge(i,j) for i in S) for j in Y if j not in S]
            F.card(miss+sum((W[i] for i in S),[]),25-k-cap,"ge",guard)
    for S in combinations(Y,6):
        F.add(*(-edge(*p) for p in combinations(S,2)))
    # All T+S induced budgets; x contributes no cross edges to T.
    # In particular this restricts blue neighbours into T for a whole
    # chosen subset, not just each B vertex separately.
    for k in (2,3,4):
        for S in combinations(Y,k):
            F.card(sum((W[i] for i in S),[])+[edge(*p) for p in combinations(S,2)],
                   1+4*k,"le")
    return F,E,lt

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
        assert not ck.propagate()[0],"no checked contradiction"
        return n

def classify(profile,split,last,secs=4):
    F,E,lt=build(profile,split,last)
    deadline=monotonic()+secs; cuts=0
    with Solver(name="g4",bootstrap_with=F.cs) as sol:
        while monotonic()<deadline:
            timer=Timer(max(.02,deadline-monotonic()),sol.interrupt);timer.start()
            try:ans=sol.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join()
            if ans is None:return "UNKNOWN",cuts
            if not ans:break
            m=set(sol.get_model())
            order=tuple(sorted(Y,key=lambda v:sum(lt(i,v) in m for i in Y if i!=v)))
            bad=0
            for S in combinations(order,6):
                edges=[E[key(i,j)] for i,j in path(S)]
                if not all(v in m for v in edges):continue
                cut=[-e for e in edges if e!=F.one]+[-lt(i,j) for i,j in zip(S,S[1:])]
                F.cs.append(cut);sol.add_clause(cut);bad+=1
            cuts+=bad
            if not bad:
                blue={p for p,v in E.items() if v in m}
                assert not any(all(key(*p) in blue for p in path(S)) for S in combinations(order,6))
                return "ordered-Y-only",(hex(sum(1<<k for k,p in enumerate(E) if p in blue)),order,cuts)
        else:return "UNKNOWN",cuts
    # Fresh solver on the final explicit formula, then independently check
    # every proof addition. No incremental proof or timeout certifies UNSAT.
    with Solver(name="g4",bootstrap_with=F.cs,with_proof=True) as cert:
        timer=Timer(5,cert.interrupt);timer.start()
        try:ans=cert.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "proof-timeout",cuts
        assert ans is False
        return "RUP",(rup(F.cs,cert.get_proof()),cuts)

profiles0=profiles()
assert len(profiles0)==10
print("q=26, s=6, 10 B profiles x 2 C degree splits",flush=True)
counts=Counter()
for i,pr in enumerate(profiles0):
    print("B",i,sorted(pr[0].edges()),pr[1],flush=True)
    for split in (2,3):
        # The weaker case covers the last-anchor case if already impossible.
        ans,data=classify(pr,split,False,3)
        counts["any",ans]+=1
        print(" split",split,"all B before x:",ans,data,flush=True)
        if ans!="RUP":
            ans,data=classify(pr,split,True,3)
            print("  x last:",ans,data,flush=True)
        counts["last",ans]+=1
    if monotonic()-start>235:break
print("totals",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
```
