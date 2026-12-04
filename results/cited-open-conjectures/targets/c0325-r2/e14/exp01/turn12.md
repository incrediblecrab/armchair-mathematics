```python
from itertools import combinations, permutations
from functools import lru_cache as memo
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(s):
    while s:
        t=s&-s
        yield t.bit_length()-1
        s-=t

@memo(None)
def flats(n,T):
    return T+tuple(f for i,j in combinations(range(n),2) for f in [(1<<i)|(1<<j)]
                   if not any(t&f==f for t in T))

def matching(F,i=0,u=0):
    yield ()
    for j in range(i,len(F)):
        if not u&F[j]:
            for g in matching(F,j+1,u|F[j]): yield (j,)+g

def canon(n,T,mark=False):
    E=set(T); inc=[[t for t in T if t>>i&1] for i in range(n)]
    twins=[sum(1<<j for j in range(n) if all(t>>j&1 or (t^(1<<i)^(1<<j)) in E for t in inc[i])
               and all(t>>i&1 or (t^(1<<i)^(1<<j)) in E for t in inc[j])) for i in range(n)]
    def f(G):
        while True:
            H=[]
            for g in G:
                d={}
                for i in bits(g):
                    k=tuple(sorted(tuple((t&a).bit_count() for a in G) for t in inc[i]))
                    d[k]=d.get(k,0)|(1<<i)
                H.extend(d[k] for k in sorted(d))
            if len(H)==len(G): break
            G=H
        cand=[(g.bit_count(),k) for k,g in enumerate(G) if g.bit_count()>1]
        if not cand:
            v=[g.bit_length()-1 for g in G]
            return tuple(sorted(sum(((t>>i)&1)<<j for j,i in enumerate(v)) for t in T))
        _,k=min(cand)
        u=G[k]; ans=None
        while u:
            a=u&-u; u&=~twins[a.bit_length()-1]
            z=f(G[:k]+[a,G[k]^a]+G[k+1:])
            if ans is None or z<ans: ans=z
        return ans
    return f([(1<<(n-1))-1,1<<(n-1)] if mark else [(1<<n)-1])

@memo(None)
def spaces(n):
    if n==2: return ((),)
    Z=set()
    for T in spaces(n-1):
        F=flats(n-1,T); W=sum(t.bit_count()-1 for t in F)
        for g in matching(F):
            if n==10 and W+n-1-sum(F[j].bit_count()-1 for j in g)>30: continue
            z={F[j] for j in g}
            Z.add(canon(n,tuple(set(T)-z)+tuple(t|(1<<(n-1)) for t in z)))
    return sorted(Z)

def M(n,T):
    return n*(n-1)//2-sum(k*(k-1)//2+k-3 for t in T if (k:=t.bit_count())>=3)

def pappus(n,T):
    L={(i,j):t for t in flats(n,T) for i in bits(t) for j in bits(t) if i!=j}
    for l,m in combinations(T,2):
        ll=list(bits(l&~m)); mm=list(bits(m&~l))
        if min(len(ll),len(mm))<3: continue
        for a,b,c in combinations(ll,3):
            for d,e,f in permutations(mm,3):
                x=L[a,e]&L[b,d]; y=L[a,f]&L[c,d]; z=L[b,f]&L[c,e]
                if x and y and z and x!=y and not L[x.bit_length()-1,y.bit_length()-1]&z:
                    return False
    return True

def meldata(n,T):
    S=[s for s in range(1<<n) if s.bit_count()>=3 and not any(s&t==s for t in T)]
    m=np.array([M(s.bit_count(),[t&s for t in T]) for s in S],dtype=np.int16)
    return np.array(S),m

def onecost(S,t):
    k=np.array([(int(s)&t).bit_count() for s in S],dtype=np.int16)
    return np.where(k>=2,k+1,0)

def marked(n,q,ws):
    ans=set()
    for T in spaces(n):
        F=flats(n,T)
        if sum(t.bit_count()-1 for t in F) not in ws or max(t.bit_count() for t in F)>q-1: continue
        deg=[sum(t>>i&1 for t in F) for i in range(n)]
        if len(F)<q or max(deg)>q-1 or not pappus(n,T): continue
        S,m=meldata(n,T)
        if min(m,default=3)<3: continue
        lim=m+[int(s).bit_count()-3 for s in S]
        costs=[onecost(S,t) for t in F]
        for g in matching(F):
            if len(F)-len(g)<q: continue
            u=sum(F[j] for j in g)
            if any(deg[i]-((u>>i)&1)>q-2 for i in range(n)): continue
            if g and np.any(sum(costs[j] for j in g)>lim): continue
            z={F[j] for j in g}
            A=canon(n+1,tuple(set(T)-z)+tuple(t|(1<<n) for t in z),True)
            if A not in ans and pappus(n+1,A): ans.add(A)
    return sorted(ans)

@memo(None)
def data(n,T):
    h=1<<n
    F=tuple(t for t in flats(n+1,T) if not t&h)
    V=tuple(t&~h for t in T if (t&~h).bit_count()>=3)
    P=flats(n,V)
    W=sum(t.bit_count()-1 for t in P)
    deg=tuple(sum(t>>i&1 for t in F) for i in range(n))
    # For B' on this side and a complete opposite side R+h,
    # M(full R+h + B') = M(R+h)+(a+1)|B'|+offset(B')-sum_{j in B'} cost_j.
    def offset(s):
        return M(s.bit_count(),[t&s for t in V])-sum(k+1 for t in P if (k:=(t&s).bit_count())>=2)
    offsets=tuple(offset((h-1)^(1<<i)) for i in range(n))
    return F,W,deg,offsets,M(n+1,T)

@memo(None)
def lib(n,T):
    F,*_=data(n,T)
    S,m=meldata(n+1,T)
    lim=m+[int(s).bit_count()-3 for s in S]
    c=[onecost(S,t) for t in F]
    ans=[]
    for g in matching(F):
        if not g or np.any(sum(c[i] for i in g)>lim): continue
        z={F[i] for i in g}
        A=tuple(sorted(tuple(set(T)-z)+tuple(t|(1<<(n+1)) for t in z)))
        if pappus(n+2,A):
            ans.append((g,sum(F[i].bit_count()+1 for i in g),sum(F[i].bit_count() for i in g)))
    return ans

@memo(None)
def domains(n,T,q,O):
    F,W,deg,off,m=data(n,T)
    G,V,d,offs,_=data(q,O)
    total=sum(t.bit_count()+1 for t in F)
    # After removing just j on the opposite side the remaining total
    # cost is total-cost_j; all single-line cliques must also fit.
    return tuple(tuple(g for g,w,size in lib(n,T)
                       if total-(m+(n+1)*(q-1)+offs[j]-3)<=w<=m+n-2 and size<=n-d[j])
                 for j in range(q))

def joint(a,T,b,O,budget):
    D=domains(a,T,b,O)
    if not all(D): return 'domain'
    E=domains(b,O,a,T)
    if not all(E): return 'domain'
    F=data(a,T)[0]; G=data(b,O)[0]
    pool=IDPool(); c=[]
    def amo(xs):
        if len(xs)<=6: c.extend([[-x,-y] for x,y in combinations(xs,2)])
        else: c.extend(CardEnc.atmost(xs,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def one(xs):
        c.append(xs); amo(xs)
    def build(F,D):
        # x[j][i] means opposite label j witnesses finite same-color flat i.
        x=[[pool.id() for _ in F] for _ in D]
        for col in zip(*x): one(list(col))
        for row,opts in zip(x,D):
            lits=[pool.id() for g in opts]
            one(lits)
            for i,v in enumerate(row):
                inc=[l for l,g in zip(lits,opts) if i in g]
                c.append([-v]+inc)
                c.extend([[-l,v] for l in inc])
        return x
    x=build(F,D); y=build(G,E)
    for i in range(a):
        for j in range(b):
            amo([x[j][k] for k,t in enumerate(F) if t>>i&1]+[y[i][k] for k,t in enumerate(G) if t>>j&1])
    with Solver(name='cadical195',bootstrap_with=c) as solver:
        solver.conf_budget(budget)
        return str(solver.solve_limited())

start=monotonic()
a,b=8,10
R=marked(a,b,{17,18,19,20})
B=marked(b,a,{27,29,30})
print("b=10 eligible marked isotypes before coupling",len(R),len(B),
      "elapsed",round(monotonic()-start,1),flush=True)
# These are exactly the W-pairs from the exhaustive b=10 screen in turn 11.
# Within each W-pair this run starts afresh; it does not depend on files.
for u,v in [(17,27),(18,27),(19,27),(20,27),(17,29),(18,29),(17,30)]:
    hist=Counter(); live=[]; liveR=set(); liveB=set()
    for T in R:
        F,U,dr,_,_=data(a,T)
        if U!=u: continue
        for O in B:
            G,V,db,_,_=data(b,O)
            if V!=v: continue
            if sum(t.bit_count() for t in F+G)>a*b: continue
            result=joint(a,T,b,O,2500)
            hist[result]+=1
            if result in ('True','None'):
                liveR.add(T); liveB.add(O)
                if len(live)<2: live.append((result,T,O))
    print("W",u,v,"counts",dict(hist),"surviving red/blue",len(liveR),len(liveB),
          "examples",live,"elapsed",round(monotonic()-start,1),flush=True)
```
