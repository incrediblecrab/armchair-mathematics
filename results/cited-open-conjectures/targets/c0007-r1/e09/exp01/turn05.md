```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from threading import Timer
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# When a red pair p,q in B has t_p+t_q=6, its common red set T in A
# has exactly 12 vertices. The six remaining vertices C=A\T each see
# exactly one of p,q in blue. Keep the entire 13-vertex graph outside T.
# First enumerate B profiles up to relabelling; do NOT assume reflection
# symmetry of AP6, or that B or T is an interval.
start=monotonic()
V=tuple(range(6))
P=tuple(combinations(V,2))
subs=[(S,tuple(combinations(S,2))) for k in range(1,7) for S in combinations(V,k)]
atlas=[g for g in nx.graph_atlas_g() if len(g)==6]
assert len(atlas)==156

@lru_cache(None)
def compositions(k,n):
    if n<0: return ()
    if k==1: return ((n,),)
    return tuple((i,)+r for i in range(n+1) for r in compositions(k-1,n-i))

def profiles(budget,a):
    q=budget-6-a
    out=[]
    for g in atlas:
        R=frozenset(tuple(sorted(p)) for p in g.edges())
        r=len(R)
        if not 3<=r<=q-15: continue
        cliques=[S for S,sp in subs if len(S)>=2 and all(p in R for p in sp)]
        if any(len(S)>=5 for S in cliques): continue
        deg=tuple(g.degree(i) for i in V)
        aut=[tuple(f[i] for i in V) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        seen=set()
        for z in compositions(6,q-15-r):
            t=tuple(d+u for d,u in zip(deg,z))
            if t in seen: continue
            seen.update(tuple(t[i] for i in perm) for perm in aut)
            if any(sum(t[i] for i in S) < 18+sum(all(g.has_edge(j,i) for i in S)
                       for j in V if j not in S)-{2:12,3:5,4:0}[len(S)] for S in cliques):
                continue
            if any(a+sum(t[i] for i in S)+sum(p not in R for p in sp)
                   >62+4*len(S)-max(0,len(S)-4) for S,sp in subs):
                continue
            tight=[p for p in R if sum(t[i] for i in p)==6]
            # Pick the most unbalanced tight pair, deterministically.
            pq=min(tight,key=lambda p:(min(t[i] for i in p),p)) if tight else None
            out.append((R,t,pq))
    return out

cases={}
for b in (90,89):
    for a in range(b-29,57,-1):
        ps=profiles(b,a)
        cases[b,a]=ps
        print("unordered profiles",b,a,len(ps),"with tight pair",sum(p is not None for _,_,p in ps),
              "tight split",dict(sorted(Counter(min(t[i] for i in p) for _,t,p in ps if p).items())),
              flush=True)

class Form:
    def __init__(self):
        self.ids=IDPool()
        self.true=self.ids.id()
        self.cl=[[self.true]]
    def add(self,xs):
        v=set(xs)
        if self.true in v or any(-i in v for i in v): return
        self.cl.append(sorted(v-{-self.true},key=abs))
    def card(self,xs,k,mode,guard=()):
        xs=list(xs)
        if mode=="le": return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if mode=="eq":
            self.card(xs,k,"ge",guard);self.card(xs,k,"le",guard);return
        k-=xs.count(self.true)
        xs=[x for x in xs if abs(x)!=self.true]
        if k<=0: return
        if k>len(xs): self.add(guard);return
        if k==1: self.add(list(guard)+xs);return
        if k==len(xs):
            for x in xs:self.add(list(guard)+[x])
            return
        for c in CardEnc.atleast(xs,bound=k,vpool=self.ids,encoding=EncType.seqcounter).clauses:
            self.add(list(guard)+c)

def outside(budget,a,R,t,pq,eT):
    F=Form(); one=F.true
    p,q=pq
    C=tuple(range(6,12))
    Y=tuple(range(13))
    x=12
    E={}
    for i,j in combinations(Y,2):
        if j==x: h=one if i<6 else -one
        elif j<6: h=-one if (i,j) in R else one
        elif i==p: h=one if j-6<t[p] else -one
        elif i==q: h=-one if j-6<t[p] else one
        else: h=F.ids.id()
        E[i,j]=h
    def edge(i,j):return E[min(i,j),max(i,j)]
    # w_i is the exact number of blue neighbours in T. Row bits are unary.
    W={}
    for i in Y:
        upper=0 if i in (p,q,x) else (min(12,t[i]) if i<6 else 12)
        W[i]=[F.ids.id() for _ in range(upper)]
        for h,k in zip(W[i],W[i][1:]): F.add([h,-k])
        if i<6:
            F.card(W[i]+[edge(i,j) for j in C],t[i],"eq")
        F.card(W[i]+[edge(i,j) for j in Y if j!=i],6,"ge")
    F.card([edge(i,j) for i,j in combinations(C,2)]+sum((W[i] for i in C),[]),a-eT,"eq")
    # Since a 12-vertex triangle-free red graph has blue clique number <=5,
    # its minimum red vertex cover has size >=7. A red triangle in Y must
    # cover that much of T in blue; a red K4 must cover all of T.
    # Also enforce the common-red-neighbour cap on ALL of Y+T, not just T.
    for k,cap in ((2,12),(3,5),(4,0),(5,-1)):
        for S in combinations(Y,k):
            guards=[edge(i,j) for i,j in combinations(S,2)]
            if one in guards: continue
            if k==5: F.add(guards);continue
            outsiders=[j for j in Y if j not in S]
            miss=[]
            for j in outsiders:
                vs={edge(i,j) for i in S}
                if one in vs: miss.append(one);continue
                vs.discard(-one)
                if not vs: miss.append(-one);continue
                if len(vs)==1: miss.append(vs.pop());continue
                h=F.ids.id(); F.add([-h,*vs])
                for v in vs:F.add([h,-v])
                miss.append(h)
            weights=sum((W[i] for i in S),[])
            F.card(weights+miss,12+len(outsiders)-cap,"ge",guards)
    F.card(E.values(),42,"le")
    # Every smaller induced graph T+S also obeys its own peeling budget.
    # For singletons/pairs/triples this cheaply bounds concentrations of w.
    for k in (1,2,3):
        for S in combinations(Y,k):
            F.card(sum((W[i] for i in S),[])+[edge(i,j) for i,j in combinations(S,2)],
                   38-eT+4*k,"le")
    return F

def checked(cs,proof):
    with Solver(name="m22",bootstrap_with=cs) as ck:
        if not ck.propagate()[0]: return 0
        count=0
        for line in proof:
            if line.startswith("d"): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",count)
            count+=1
            if not c:return count
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return count

def classify(F,sec=1.5):
    with Solver(name="g4",bootstrap_with=F.cl,with_proof=True) as sol:
        sol.conf_budget(3500)
        timer=Timer(sec,sol.interrupt);timer.start()
        try: answer=sol.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join()
        if answer is None:return "UNKNOWN",0
        if answer:return "relaxed-SAT",0
        return "RUP",checked(F.cl,sol.get_proof())

# Independently determine the entire e(T) spectrum directly from the
# definitions rather than presupposing which e(T) values to branch on.
F=Form()
D={p:F.ids.id() for p in combinations(range(12),2)}
for tri in combinations(range(12),3):F.add(D[p] for p in combinations(tri,2))
for u,b,c,d,e,f in combinations(range(12),6):
    F.add(-D[p] for p in ((u,f),(b,f),(b,e),(c,e),(c,d)))
hist=Counter()
with Solver(name="g4",bootstrap_with=F.cl) as sol:
    while sol.solve():
        m=set(sol.get_model())
        hist[sum(h in m for h in D.values())]+=1
        sol.add_clause([-h if h in m else h for h in D.values()])
print("complete ordered T catalogue by blue size",dict(sorted(hist.items())),flush=True)

# Screen hardest-budget projections in round-robin order. A surviving
# 13-vertex profile is NOT an avoiding colouring of the 25-vertex graph.
queue=[]
for b,a in ((90,61),(89,60),(90,60),(89,59)):
    ps=[h for h in cases[b,a] if h[2] is not None]
    queue.append([(b,a,k,h) for k,h in enumerate(ps)])
counts=Counter();steps=Counter()
for k in range(max(map(len,queue))):
    for seq in queue:
        if k>=len(seq):continue
        b,a,idx,(R,t,pq)=seq[k]
        for eT in sorted(hist):
            if monotonic()-start>235:break
            ans,n=classify(outside(b,a,R,t,pq,eT))
            counts[b,a,eT,ans]+=1
            steps[b,a,eT]+=n
        if monotonic()-start>235:break
    if monotonic()-start>235:break
    if k in (0,4,19):print("completed profile index",k,"elapsed",round(monotonic()-start,1),flush=True)
print("13-vertex projection results",sorted(counts.items()),flush=True)
print("checked RUP additions",sorted(steps.items()),flush=True)
```
