```python
from itertools import combinations
from collections import Counter
from time import monotonic
import random
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
from pysat.solvers import Solver

faces=[[0,6,7,1,12,13,2,9,8],[3,4,16,5],[0,6,7,1,14,4,3,11,10],
       [0,8,9,2,15,5,3,11,10],[1,12,13,2,15,5,16,4,14]]
def edge(a,b): return tuple(sorted((a,b)))
base=sorted({edge(a,b) for f in faces for a,b in zip(f,f[1:]+f[:1]) if 16 not in (a,b)})
P=[];es=[];states=[]
for j,f in enumerate(faces):
    fp=[(a,b) for a,b in combinations(range(len(f)),2) if 16 not in (f[a],f[b]) and edge(f[a],f[b]) not in base]
    idx=list(range(len(P),len(P)+len(fp)))
    P.extend((j,a,b) for a,b in fp); es.extend(edge(f[a],f[b]) for a,b in fp)
    def enum(pos,allowed,m):
        yield m
        while allowed:
            k=(allowed&-allowed).bit_length()-1;allowed^=1<<k
            a,b=fp[k]
            nxt=allowed
            for l,(c,d) in enumerate(fp):
                if a<c<b<d or c<a<d<b: nxt &= ~(1<<l)
            yield from enum(k+1,nxt,m|(1<<k))
    states.append((idx,list(enum(0,(1<<len(fp))-1,0))))
inc=[[-(i+1),-(j+1)] for i,(fi,a,b) in enumerate(P) for j,(fj,c,d) in enumerate(P[:i])
     if es[i]==es[j] or fi==fj and (a<c<b<d or c<a<d<b)]
N=len(P)
def cov(a):
    return [[i+1 for i,(u,v) in enumerate(es) if u in s and v in s]
            for s in combinations(range(16),a+1) if not any(u in s and v in s for u,v in base)]
def alpha(E):
    adj=[0]*16
    for u,v in E: adj[u]|=1<<v;adj[v]|=1<<u
    def rec(m):
        if not m:return 0
        bit=m&-m;i=bit.bit_length()-1
        return max(rec(m^bit),1+rec(m&~(adj[i]|bit)))
    return rec(65535)
def cycles(E):
    adj=[[] for _ in range(16)]
    for i,(u,v) in enumerate(E):
        adj[u].append((v,1<<i));adj[v].append((u,1<<i))
    cs=[]
    def visit(r,u,seen,m,d,first):
        for v,b in adj[u]:
            if v==r and d in (2,4,6) and first<u: cs.append((m|b,(8-d)//2))
            if d<6 and v>r and not seen>>v&1: visit(r,v,seen|1<<v,m|b,d+1,v if d==0 else first)
    for r in range(16):visit(r,r,1<<r,0,0,-1)
    return cs
def assess(ids,cap):
    E=base+[es[i] for i in ids];cs=cycles(E)
    # A packing of constraints with disjoint edge sets is a rigorous lower bound.
    used=lb=0
    for m,d in sorted(cs,key=lambda t:-t[1]):
        if not used&m: used|=m;lb+=d
    if lb>cap:return None
    rr=[];cc=[]
    for j,(m,d) in enumerate(cs):
        while m:
            b=m&-m;m-=b;rr.append(j);cc.append(b.bit_length()-1)
    n=len(E)
    M=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(len(cs),n))
    res=milp(np.ones(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),np.full(n,3)),
             constraints=LinearConstraint(M,[d for m,d in cs],np.inf),options={'time_limit':0.8})
    if res.x is None:return None
    q=[int(round(x)) for x in res.x]
    assert all(0<=v<=3 for v in q)
    assert all(sum(x for i,x in enumerate(q) if m>>i&1)>=d for m,d in cs)
    return sum(q),[(e,x) for e,x in zip(E,q) if x]
rng=random.Random(58291)
for a,seconds in [(4,75),(5,65)]:
    clauses=cov(a)
    for mode in ('projection','sample'):
        start=monotonic()
        with Solver(name='cadical195',bootstrap_with=inc+clauses) as S:
            if mode=='projection':
                for f,(idx,ms) in enumerate(states):
                    # Only minimal projections need a SAT query; all supersets of
                    # a known feasible projection can use that very same witness.
                    viable=set();mins=[];queries=0
                    for m in sorted(ms,key=int.bit_count):
                        z=m; ok=False
                        while z:
                            b=z&-z;z-=b
                            if m^b in viable:ok=True;break
                        if not ok:
                            queries+=1
                            ok=S.solve(assumptions=[-(i+1) for t,i in enumerate(idx) if not m>>t&1])
                            if ok: mins.append(m)
                        if ok:viable.add(m)
                    print('A<=',a,'face',f,'viable',len(viable),'minimal',dict(Counter(m.bit_count() for m in mins)),'queries',queries,flush=True)
                continue
            best=100;count=0;last=0
            while monotonic()-start<seconds and S.solve():
                ids={x-1 for x in S.get_model() if 1<=x<=N}
                order=list(ids);rng.shuffle(order)
                counts=[sum(x-1 in ids for x in c) for c in clauses]
                hit={i:[j for j,c in enumerate(clauses) if i+1 in c] for i in ids}
                for i in order:
                    if all(counts[j]>1 for j in hit[i]):
                        ids.remove(i)
                        for j in hit[i]:counts[j]-=1
                ids=sorted(ids);S.add_clause([-(i+1) for i in ids]);count+=1
                val=assess(ids,best-1)
                if val and val[0]<best:
                    best,rep=val;last=count
                    print('upper witness',a,'C',best,'alpha',alpha(base+[es[i] for i in ids]),'placements',
                          [(es[i],P[i][0]) for i in ids],'q',rep,'model',count,flush=True)
                if (a,best) in [(5,15),(4,20)]:break
            print('sample',a,'tested',count,'best',best,'last improved',last,'seconds',round(monotonic()-start,1),flush=True)
```
