```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Remove the ordering assumption from the s=6 exclusions. If every blue
# neighbour of a degree-six x has degree >=7, its local degree constraints
# still hold even when x is not first among the degree-six vertices.
start = monotonic()
B = tuple(range(6))
C = tuple(range(6,12))
Y = tuple(range(13))
P = tuple(combinations(B,2))
atlas = [G for G in nx.graph_atlas_g() if len(G)==6]
def path(S):
    a,b,c,d,e,f=S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def key(i,j): return min(i,j),max(i,j)
@lru_cache(None)
def parts(k,n):
    if n<0:return ()
    if k==0:return ((),) if n==0 else ()
    return tuple((i,)+u for i in range(n+1) for u in parts(k-1,n-i))

def bprofiles(q,a):
    out=[]
    for G in atlas:
        r=G.number_of_edges()
        if not 3<=r<=q-21:continue
        if any(len(K)>=5 for H in (G,nx.complement(G)) for K in nx.find_cliques(H)):continue
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        seen=set(); feasible=[]
        for z in parts(6,q-21-r):
            t=tuple(G.degree(i)+1+z[i] for i in B)
            if t in seen:continue
            seen.update(tuple(t[f[i]] for i in B) for f in aut)
            ok=True
            for k in range(1,7):
                for K in combinations(B,k):
                    blue=sum(not G.has_edge(*p) for p in combinations(K,2))
                    if a+sum(t[i] for i in K)+blue>62+4*k-max(0,k-4):ok=False
                    if not blue and 2<=k<=4:
                        cm=sum(all(G.has_edge(i,j) for i in K) for j in B if j not in K)
                        if sum(t[i] for i in K)<18+cm-{2:12,3:5,4:0}[k]:ok=False
            if ok:feasible.append(t)
        if not feasible:continue
        # The anchor can occupy ANY of seven positions in B+x.
        if not any(all(any(G.has_edge(i,j) for i,j in path(S) if 6 not in (i,j))
                       for S in combinations(p,6)) for p in permutations(range(7))):continue
        for t in feasible:
            tight=tuple((i,j) for i,j in G.edges() if t[i]+t[j]==6)
            out.append((G,t,tight))
    return out

def croots(a,z):
    out=[]
    for H in atlas:
        r=H.number_of_edges()
        if not r or max(map(len,nx.find_cliques(H)))>=4:continue
        low=[H.degree(i)+1 if H.degree(i) else 0 for i in B]
        seen=set()
        aut=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        for u in parts(6,a-z-15+r-sum(low)):
            h=tuple(d+e for d,e in zip(low,u))
            if h in seen:continue
            seen.update(tuple(h[f[i]] for i in B) for f in aut)
            if max(h)>42-z:continue
            if any(h[i]+h[j]<7 for i,j in H.edges()):continue
            if any(sum(h[i] for i in K)<12 for K in combinations(B,3)
                   if all(H.has_edge(*p) for p in combinations(K,2))):continue
            if any(z+sum(h[i] for i in S)+sum(not H.has_edge(*p) for p in combinations(S,2))
                   >38+4*len(S) for k in range(2,7) for S in combinations(B,k)):continue
            out.append((H,h))
    return out

class Formula:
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
            u=self.ids.id();self.cache[k]=u
            self.add(-u,*v)
            for h in v:self.add(u,-h)
        return self.cache[k]

def build(z,bpr,cpr):
    G,t,tight=bpr
    H,h=cpr
    F=Formula();one=F.one
    pairs=tuple(combinations(Y,2));E={};L={p:F.ids.id() for p in pairs}
    def lt(i,j):return L[i,j] if i<j else -L[j,i]
    for i,j in pairs:
        if j==12:v=one if i in B else -one
        elif j in B:v=-one if G.has_edge(i,j) else one
        elif i in C:v=-one if H.has_edge(i-6,j-6) else one
        else:v=F.ids.id()
        E[i,j]=v
    def edge(i,j):return E[key(i,j)]
    for i,j,k in combinations(Y,3):
        F.add(-lt(i,j),-lt(j,k),lt(i,k));F.add(lt(i,j),lt(j,k),-lt(i,k))
    for D,graph,weights in ((B,G,t),(C,H,h)):
        for i,j in combinations(B,2):
            if weights[i]==weights[j] and (set(graph[i])-{j})==(set(graph[j])-{i}):
                F.add(lt(D[i],D[j]))
    W={12:[]}
    for i in B:
        W[i]=[F.ids.id() for _ in range(min(42-z,t[i]))]
        for u,v in zip(W[i],W[i][1:]):F.add(u,-v)
        F.card(W[i]+[edge(i,j) for j in C],t[i],"eq")
    W.update({i:[one]*h[i-6] for i in C})
    for i,j in tight:
        for u in W[i]+W[j]:F.add(-u)
        for v in C:
            F.add(edge(i,v),edge(j,v));F.add(-edge(i,v),-edge(j,v))
    for v in C:F.card(W[v]+[edge(v,j) for j in Y if v!=j],6,"ge")
    F.card(E.values(),42,"le")
    for i,j in G.edges():
        miss=[F.either((edge(i,v),edge(j,v))) for v in C]
        F.card(miss+W[i]+W[j],7,"ge",[-F.either(W[i]+W[j])])
    for k,cap in ((2,12),(3,5),(4,0),(5,-1)):
        for S in combinations(Y,k):
            guard=[edge(*p) for p in combinations(S,2)]
            if one in guard:continue
            if k==5:F.add(*guard);continue
            miss=[F.either(edge(i,j) for i in S) for j in Y if j not in S]
            F.card(miss+sum((W[i] for i in S),[]),25-k-cap,"ge",guard)
    for S in combinations(Y,6):F.add(*(-edge(*p) for p in combinations(S,2)))
    for k in (2,3,4):
        for S in combinations(Y,k):
            F.card(sum((W[i] for i in S),[])+[edge(*p) for p in combinations(S,2)],
                   38-z+4*k,"le")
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

def classify(z,bpr,cpr,secs=4):
    F,E,lt=build(z,bpr,cpr)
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
                cut=[-v for v in edges if v!=F.one]+[-lt(i,j) for i,j in zip(S,S[1:])]
                F.cs.append(cut);sol.add_clause(cut);bad+=1
            cuts+=bad
            if not bad:return "ordered-Y-only",(hex(sum(1<<k for k,p in enumerate(E) if E[p] in m)),order)
        else:return "UNKNOWN",cuts
    with Solver(name="g4",bootstrap_with=F.cs,with_proof=True) as cert:
        timer=Timer(6,cert.interrupt);timer.start()
        try:ans=cert.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "proof-timeout",cuts
        assert ans is False
        return "RUP",rup(F.cs,cert.get_proof())

for budget in (90,89):
    for a in range(58,budget-28):
        q=budget-6-a
        bs=bprofiles(q,a)
        print("budget,e(A),q:",budget,a,q,"B profiles",len(bs),
              "without tight pair",sum(not pr[2] for pr in bs),flush=True)
        counts=Counter();steps=0
        for bi,pr in enumerate(bs):
            if not pr[2]:
                counts["no tight pair"]+=1
                continue
            for z in (37,38):
                for ci,cr in enumerate(croots(a,z)):
                    # Tight-pair vertices have ALL their A-neighbours in C.
                    active=set(i for p in pr[2] for i in p)
                    lower=6+15-pr[0].number_of_edges()+15-cr[0].number_of_edges()+sum(pr[1][i] for i in active)
                    if lower>42:
                        counts["Y edge cap"]+=1
                        continue
                    if monotonic()-start>235:
                        counts["unattempted"]+=1
                        continue
                    ans,data=classify(z,pr,cr)
                    counts[ans]+=1
                    if ans=="RUP":steps+=data
                    else:print("  unresolved B,C,e(T):",bi,ci,z,ans,data,flush=True)
        print("  outcomes",dict(counts),"checked RUP additions",steps,flush=True)

print("elapsed",round(monotonic()-start,1),flush=True)
```
