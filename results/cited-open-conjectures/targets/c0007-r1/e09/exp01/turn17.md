```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Both pointer budgets: test the case of TWO DISJOINT red-triangle-free
# 12-sets. There is exactly one vertex x left over. Account for every
# possible order on each block+x before projecting to the red neighbours
# of x. The blocks need not be intervals, and x need not have degree six.
start=monotonic()
V=tuple(range(12))
P=tuple(combinations(V,2))
idx={p:k for k,p in enumerate(P)}
def path(s):
    a,b,c,d,e,f=s
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
cs=[[1+idx[p] for p in combinations(s,2)] for s in combinations(V,3)]
cs += [[-1-idx[p] for p in path(s)] for s in combinations(V,6)]
cat=[]
with Solver(name='g4',bootstrap_with=cs) as sol:
    while sol.solve():
        m=set(sol.get_model())
        T=sum(1<<k for k in range(66) if k+1 in m)
        cat.append(T)
        sol.add_clause([-(k+1) if T>>k&1 else k+1 for k in range(66)])
assert Counter(t.bit_count() for t in cat)=={37:30,38:271}

full=(1<<4096)-1
sup=[full]*4096
for v in V:
    sup[1<<v]=sum(1<<m for m in range(4096) if m>>v&1)
for m in range(1,4096):
    b=m&-m
    if m!=b:sup[m]=sup[b]&sup[m^b]
weight=[sum(1<<m for m in range(4096) if m.bit_count()==k) for k in range(13)]
def members(b):
    while b:
        v=b&-b;b^=v
        yield v.bit_length()-1

patterns=[]
for gap in range(13):
    order=list(V);order.insert(gap,12)
    shapes=set()
    for K in combinations(V,5):
        S=tuple(v for v in order if v==12 or v in K)
        fixed=touch=0
        for p in path(S):
            if 12 in p:touch|=1<<min(p)
            else:fixed|=1<<idx[tuple(sorted(p))]
        shapes.add((fixed,touch))
    patterns.append(shapes)

reps=[]; ext=[]
for T in sorted(cat):
    z=T.bit_count()
    R=nx.Graph();R.add_nodes_from(V);R.add_edges_from(p for i,p in enumerate(P) if not T>>i&1)
    for k,H in enumerate(reps):
        gm=nx.isomorphism.GraphMatcher(R,H)
        if gm.is_isomorphic():
            perm=gm.mapping
            break
    else:
        k=len(reps);reps.append(R);ext.append(set());perm={i:i for i in V}
    allowed=0
    for shapes in patterns:
        good=sum(weight[1:43-z])
        for fixed,touch in shapes:
            if T&fixed==fixed:good&=~sup[touch]
        allowed|=good
    for m in members(allowed):
        ext[k].add(sum(1<<perm[v] for v in members(m)))
assert len(reps)==5
print("ordered-realizable one-block margins, before quotient:",
      [(66-R.number_of_edges(),dict(sorted(Counter(m.bit_count() for m in xs).items())))
       for R,xs in zip(reps,ext)],flush=True)

# The remaining red graph on the vertices red to x is the only fixed
# structure used by the crossing test. Merge isomorphic residual graphs.
types=[]; buckets=defaultdict(list); margins=set()
for R,masks in zip(reps,ext):
    z=66-R.number_of_edges()
    for m in sorted(masks):
        I=tuple(v for v in V if not m>>v&1)
        G=nx.convert_node_labels_to_integers(R.subgraph(I),ordering="sorted")
        sig=tuple(sorted((G.degree(i),tuple(sorted(G.degree(j) for j in G[i]))) for i in G))
        for k in buckets[sig]:
            if nx.is_isomorphic(G,types[k]):break
        else:
            k=len(types);types.append(G);buckets[sig].append(k)
        margins.add((z,m.bit_count(),k))
print("residual red types",len(types),"distinct (blue size, x degree, type) margins",len(margins),flush=True)

# A matching of weight nu* in G forces >= ceil(nu* tau(J)) crossing
# blue edges: each red edge of G sees a vertex cover of J through its
# two rows. Twice nu* is the ordinary bipartite double-cover matching.
metrics=[]
for G in types:
    n=len(G)
    tau=n-max(map(len,nx.find_cliques(nx.complement(G))))
    D=nx.Graph();D.add_nodes_from(range(2*n))
    D.add_edges_from((i,n+j) for i in G for j in G[i])
    twice=len(nx.algorithms.bipartite.maximum_matching(D,top_nodes=range(n)))//2
    metrics.append((tau,twice))

@lru_cache(None)
def cheap(g,j):
    G,J=types[g],types[j]
    n,m=len(G),len(J)
    tau,mu=metrics[g]; tv,mv=metrics[j]
    bound=max((mu*tv+1)//2,(mv*tau+1)//2)
    # A red pair x,i has at most 12 common red neighbours.
    bound=max(bound,sum(max(0,G.degree(i)+m-12) for i in G),
              sum(max(0,J.degree(v)+n-12) for v in J))
    # A red triple x,i,v has <=5 common red neighbours. Sum the
    # resulting inequalities, allowing X_iv to deactivate its own row.
    coeff=Counter();need=0
    for i in G:
        for v in J:
            d=G.degree(i)+J.degree(v)-5
            if d<=0:continue
            need+=d;coeff[i,v]+=d
            for u in G[i]:coeff[u,v]+=1
            for w in J[v]:coeff[i,w]+=1
    s=0
    for k,c in enumerate(sorted(coeff.values(),reverse=True),1):
        s+=c
        if s>=need:
            bound=max(bound,k);break
    return bound

def rup(cs,proof):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        count=0
        for line in proof:
            if line.startswith('d'):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",count)
            count+=1
            if not c:return count
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return count

@lru_cache(None)
def test(g,j,lo,hi):
    G,J=types[g],types[j]
    n,m=len(G),len(J)
    def X(i,v):return 1+i*m+v
    cs=[]
    for a,b in G.edges():
        for u,v in J.edges():cs.append([X(a,u),X(a,v),X(b,u),X(b,v)])
    for i in G:
        row=[X(i,v) for v in J]
        # At most 12 common red neighbours of x and i.
        for S in combinations(row,13-G.degree(i)):cs.append(list(S))
    for v in J:
        col=[X(i,v) for i in G]
        for S in combinations(col,13-J.degree(v)):cs.append(list(S))
    for i in G:
        for v in J:
            eligible=[X(h,v) for h in G[i]]+[X(i,w) for w in J[v]]
            for S in combinations(eligible,6):cs.append([X(i,v),*S])
    xs=list(range(1,1+n*m))
    enc=CardEnc.atmost(xs,bound=hi,top_id=n*m,encoding=EncType.seqcounter)
    cs+=enc.clauses
    if lo>0:cs+=CardEnc.atleast(xs,bound=lo,top_id=enc.nv,encoding=EncType.seqcounter).clauses
    with Solver(name='g4',bootstrap_with=cs,with_proof=True) as sol:
        sol.conf_budget(9000)
        timer=Timer(1.3,sol.interrupt);timer.start()
        try:ans=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "UNKNOWN",0
        if not ans:return "RUP",rup(cs,sol.get_proof())
        model=set(sol.get_model())
        return "residual-SAT",sum(i in model for i in xs)

tasks=defaultdict(list)
counts=Counter()
for (z,d,g),(w,e,j) in combinations_with_replacement(sorted(margins),2):
    if d+e<6:continue
    for budget in (90,89):
        base=z+w+d+e
        G,J=types[g],types[j]
        size=len(G)+len(J)
        internal=sum(len(K)*(len(K)-1)//2-K.number_of_edges() for K in (G,J))
        hi=min(budget-base,4*size-10-internal)
        lo=0
        if d+e==6:
            lo=max(0,58-internal)
            hi=min(hi,budget-29-internal)
        gg,jj=sorted((g,j))
        if hi<max(lo,cheap(gg,jj)):
            counts[budget,"arithmetic"]+=1
        else:
            tasks[gg,jj,lo,hi].append((budget,z,w,d,e))
print("arithmetic exclusions",dict(counts),"distinct residual SAT tasks",len(tasks),flush=True)
proofs=0; first={}; splits=Counter()
for case,uses in sorted(tasks.items(),key=lambda kv:(-len(kv[1]),kv[0])):
    if monotonic()-start>235:
        for b,*_ in uses:counts[b,"not attempted"]+=1
        continue
    ans,val=test(*case)
    if ans=="RUP":proofs+=val
    for b,z,w,d,e in uses:
        counts[b,ans]+=1
        if ans=="residual-SAT":
            splits[b,z,w,d,e]+=1
            if b not in first:
                first[b]=(case,(z,w,d,e),val)
print("disjoint-block outcomes by margin pair",sorted(counts.items()),flush=True)
print("checked RUP additions",proofs,"first residual-only models",first,flush=True)
print("surviving (budget,z,w,d,e) multiplicities",sorted(splits.items()),
      "elapsed",round(monotonic()-start,1),flush=True)
```
