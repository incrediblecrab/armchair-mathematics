```python
import time, random
from collections import Counter, deque
from itertools import combinations
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = time.monotonic()
rng = random.Random(5739031)

def edge(u,v):
    return min(u,v),max(u,v)

def cycle_edges(F):
    return [edge(x,F[(i+1)%len(F)]) for i,x in enumerate(F)]

def sample_body(d):
    F=[tuple(range(7)),tuple(reversed(range(7)))]
    n=7
    seq=[]
    for step in range(d-1):
        cnt=Counter(v for H in F for v in H)
        f,y=(0,0) if not step else rng.choice([(f,y) for f,H in enumerate(F) for y in H if cnt[y]==2])
        seq.append((f,y))
        H=F[f]; i=H.index(y); u,v=H[i-1],H[(i+1)%7]
        z=n; P=tuple(range(n+1,n+5)); n+=5
        F[f]=H[:i]+(z,)+H[i+1:]
        F.extend([(u,y)+P+(z,), (v,z)+P[::-1]+(y,)])
    es=sorted({e for H in F for e in cycle_edges(H)})
    adj=[[] for _ in range(n)]
    for u,v in es: adj[u].append(v); adj[v].append(u)
    ids=list(range(1,len(es)+1)); rng.shuffle(ids)
    ix=dict(zip(es,ids)); clauses=[]
    def visit(P):
        if len(P)==7:
            if P[0] in adj[P[-1]] and P[1]<P[-1]:
                clauses.append([ix[e] for e in cycle_edges(P)])
        else:
            for v in adj[P[-1]]:
                if v>P[0] and v not in P: visit(P+[v])
    for u in range(n): visit([u])
    for H in F:
        for triple in combinations(cycle_edges(H),3):
            clauses.append([-ix[e] for e in triple])
    clauses+=CardEnc.equals(ids,d+1,top_id=len(es),encoding=EncType.seqcounter).clauses
    with Solver(name='g3',bootstrap_with=clauses) as s:
        for _ in range(rng.randrange(1,18)):
            if not s.solve(): break
            pos=set(s.get_model())
            R=tuple(e for e in es if ix[e] in pos)
            s.add_clause([-ix[e] for e in R])
    G=nx.Graph(); G.add_nodes_from(range(n)); ins={}
    for u,v in es:
        if (u,v) in R:
            ins[u,v]=(n,n+1); ins[v,u]=(n+1,n)
            nx.add_path(G,(u,n,n+1,v)); n+=2
        else: G.add_edge(u,v)
    rims=[]
    for H in F:
        V=[]
        for i,u in enumerate(H): V.extend((u,)+ins.get((u,H[(i+1)%7]),()))
        assert len(V) in (9,11)
        if len(V)==11: rims.append(tuple(V))
    assert len(rims)==2
    return G,rims,seq,R

def words(P=()):
    if len(P)==11:
        if P[0]+P[-1] in (4,5): yield P
    else:
        for x in range(1,5):
            if not P or P[-1]+x in (4,5): yield from words(P+(x,))
allwords=list(words())
heavy=[w for w in allwords if w.count(4)>=3]

def par_dist(G,u,v):
    D={(u,0):0}; q=deque([(u,0)])
    while q:
        x,b=q.popleft(); j=D[x,b]
        if j==8: continue
        for y in G[x]:
            k=(y,1-b)
            if k not in D: D[k]=j+1; q.append(k)
    return D.get((v,0),9),D.get((v,1),9)

def capped(base,mode):
    B,rims,seq,R=base
    for attempt in range(1000):
        G=B.copy()
        W=[rng.choice(heavy if mode&(1<<i) and heavy else allwords) for i in range(2)]
        for rim,P in zip(rims,W):
            h=len(G); G.add_node(h)
            for v,p in zip(rim,P):
                e,o=par_dist(G,h,v)
                if not 9-o<=2*p<=e: break
                for L in (2*p,9-2*p):
                    n=len(G); nx.add_path(G,[h,*range(n,n+L-1),v])
            else: continue
            break
        else:
            assert nx.check_planarity(G)[0]
            return G,W,attempt

def tree_lp(G):
    # Every variable is a mass on an independent subset of one bag.
    # Matching separator histograms glue to a distribution on global independent sets.
    width,T=nx.approximation.treewidth_min_fill_in(G)
    root=next(iter(T))
    bags=list(nx.bfs_tree(T,root))
    idx={B:i for i,B in enumerate(bags)}
    parent=[-1]+[idx[next(B for B in T[bags[i]] if idx[B]<i)] for i in range(1,len(bags))]
    sep=[0]+[sum(1<<v for v in bags[i]&bags[parent[i]]) for i in range(1,len(bags))]
    states=[]; owner=[]; seen=set(); offset=[]
    er=[]; ec=[]; ev=[]; cr=[]; cc=[]
    nc=0; ne=0
    for i,B in enumerate(bags):
        S=[0]
        for v in sorted(B):
            nb=sum(1<<u for u in G[v] if u in B)
            S += [m|(1<<v) for m in S if not m&nb]
        states.append(S); offset.append(nc)
        fresh=sorted(B-seen); owner.append(fresh); seen.update(B)
        for j,m in enumerate(S):
            for v in fresh:
                if m>>v&1: cr.append(v); cc.append(nc+j)
        if i:
            p=parent[i]; hist={}
            for j,m in enumerate(S):
                k=m&sep[i]
                if k not in hist: hist[k]=ne; ne+=1
                er.append(hist[k]); ec.append(nc+j); ev.append(1)
            for j,m in enumerate(states[p]):
                er.append(hist[m&sep[i]]); ec.append(offset[p]+j); ev.append(-1)
        nc+=len(S)
    E=coo_matrix((np.array(ev,dtype=np.int64),(er,ec)),shape=(ne,nc)).tocsr()
    C=coo_matrix((np.ones(len(cr),dtype=np.int64),(cr,cc)),shape=(len(G),nc)).tocsr()
    c=np.zeros(nc); c[:len(states[0])]=1
    sol=linprog(c,A_eq=E,b_eq=np.zeros(ne),A_ub=-C,b_ub=-np.ones(len(G)),
                bounds=(0,None),method="highs-ds",options={"time_limit":12})
    if not sol.success: return None,None,None,None,width
    f=Fraction(float(sol.fun)).limit_denominator(10**6)
    def den(x):
        D=1
        for t in set(np.round(x,12)):
            D=lcm(D,Fraction(float(t)).limit_denominator(10**6).denominator)
            if D>10**12: return None
        return D
    upper=None
    for D in (f.denominator,den(sol.x)):
        if D is None: continue
        a=np.rint(sol.x*D).astype(np.int64)
        if a.min()<0 or np.any(E@a): continue
        b=int((C@a).min())
        if b:
            upper=Fraction(int(a[:len(states[0])].sum()),b)
            break
    x=-sol.ineqlin.marginals
    D=den(x) or 10**8
    w=[max(0,int(round(t*D))) for t in x]
    # Exact maximum-weight independent set, with each vertex charged to its first bag.
    values=[[sum(w[v] for v in owner[i] if m>>v&1) for m in S] for i,S in enumerate(states)]
    for i in range(len(bags)-1,0,-1):
        msg={}
        for m,a in zip(states[i],values[i]):
            k=m&sep[i]
            if k not in msg or msg[k]<a: msg[k]=a
        p=parent[i]
        for j,m in enumerate(states[p]): values[p][j]+=msg[m&sep[i]]
    A=max(values[0]); W=sum(w)
    lower=Fraction(W,A) if A else None
    if lower is not None and upper is not None: assert lower<=upper
    return lower,upper,w,A,width

stats={d:Counter() for d in range(3,9)}
hist={d:Counter() for d in stats}
best=None; bestinfo=None
nrun=0
while time.monotonic()-start<225:
    d=3+nrun%6
    base=sample_body(d)
    G,labels,rejected=capped(base,(nrun//6)%4)
    lo,hi,w,A,width=tree_lp(G)
    s=stats[d]; s["graphs"]+=1; s["inadmissible_resampled"]+=rejected
    if lo is not None and lo==hi:
        s["exact"]+=1; hist[d][str(lo)]+=1
    if hi is not None and hi<=Fraction(7,3): s["excluded"]+=1
    if lo is not None and (best is None or lo>best):
        best=lo
        bestinfo=(d,base[2],base[3],base[1],labels,len(G),width,sum(w),A,
                  [(v,t) for v,t in enumerate(w) if t],str(hi))
    nrun+=1
    if nrun<=6 or nrun%100==0 or (lo is not None and 3*sum(w)>7*A):
        print("run",nrun,"d",d,"bounds",str(lo),str(hi),"width",width,
              "elapsed",round(time.monotonic()-start,1),flush=True)
    if lo is not None and 3*sum(w)>7*A: break
print("per depth",[(d,dict(stats[d]),dict(hist[d])) for d in stats],flush=True)
print("best lower",best,"(d,sequence,repairs,rims,labels,n,width,W,A,positive weights,upper)",bestinfo,flush=True)
```
