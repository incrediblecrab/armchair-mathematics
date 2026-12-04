```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        u=m&-m; yield u.bit_length()-1; m-=u
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(C(I,2)))
@lru_cache(None)
def lifts(I):
    return [sum(1<<j for i,j in enumerate(I) if z>>i&1) for z in range(1<<len(I))]
F1,F2=defaultdict(set),defaultdict(set)
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]): E[i]|=1<<j; E[j]|=1<<i
    F1[sig(E,range(5))].add(E[5]&31)
    F2[sig(E,range(4))].add((E[4]&15,E[5]&15,E[5]>>4&1))
@lru_cache(maxsize=4096)
def masks(A):
    U=set(range(1<<len(A)))
    for I in C(range(len(A)),5):
        S=sig(A,I)
        if S in F1:
            L=lifts(I); bad={L[z] for z in F1[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)
def badpairs(A,Z):
    bad=defaultdict(int)
    for I in C(range(len(A)),4):
        S=sig(A,I)
        if S not in F2: continue
        L=lifts(I); d=defaultdict(list)
        for z in Z: d[z&L[-1]].append(z)
        for a,b,e in F2[S]:
            for z in d[L[a]]:
                for w in d[L[b]]: bad[z,w]|=1<<e
    return bad
def seed(q,L):
    A=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
    for z in (51,q,*L): A=add(A,z)
    return A
seeds=[(seed(q,L),s,t) for q,L,s,t in
       [(45,(118,),4,8),(45,(104,374),8,9),(45,(120,374),8,9),(57,(124,374),8,9)]]

def amalgams(A,S,T,side):
    n=len(A); ans=defaultdict(set)
    for B,S0,T0 in seeds:
        fixed=(6,1,0,3)+((7,S0,T0) if side==2 else (2,4,5))
        image=(6,1,0,3)+((7,S,T) if side==2 else (2,4,5))
        if sig(A,image)!=sig(B,fixed): continue
        roles=(2,4,5) if side==2 else (7,S0,T0)
        def walk(D,mp,k):
            if k==3:
                ids=[mp[u] for u in roles]
                def code(i): return i if i<n else n+(D[i]&((1<<n)-1))
                p,s,t=map(code,ids)
                ans[p-n].add((s,t))
                return
            u=roles[k]
            if u in mp:
                walk(D,mp,k+1); return
            on=sum(1<<j for i,j in mp.items() if B[i]>>u&1)
            known=sum(1<<j for j in mp.values())
            if k:
                for j,a in enumerate(D):
                    if not known>>j&1 and a&known==on:
                        walk(D,{**mp,u:j},k+1)
            for z in masks(D):
                if z&known==on: walk(add(D,z),{**mp,u:len(D)},k+1)
        walk(A,dict(zip(fixed,image)),0)
    return ans

def check(A,S,T):
    n=len(A); Z=masks(A); ban=badpairs(A,Z)
    hit={s:amalgams(A,S,T,s) for s in (1,2)}
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not (h==0 and z&140)
        and not (h==1 and z&8 and z&3 in (1,2) and z not in hit[z&3])]
    ti={a:n+k for k,a in enumerate(ty)}
    K=n+len(ty); nb=[set(bits(a|1<<j)) for j,a in enumerate(A)]
    N=[set(v) for v in nb]+[{i} for i in range(n,K)]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        var=pool.id; put=sol.add_clause
        use=[0]*n+[var() for _ in ty]
        budget,conf,witness,mixed=[var() for _ in range(4)]
        for i,(z,h) in enumerate(ty,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(ty,n):
                b=ban[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and b==3: put([-conf,-use[i],-use[j]])
                if not b&2: N[i].add(j)
        for s,b in ((1,2),(2,3)):
            V=[use[i] for i,(z,h) in enumerate(ty,n) if h==1 and z&3==s]
            for cl in CardEnc.atmost(V,bound=b,vpool=pool).clauses: put([-budget]+cl)
        rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
        idx=lambda d:ix[tuple(sorted(d))]
        @lru_cache(None)
        def dest(c):
            choices=[nb[i] if i<n else bits(ty[i-n][0]) for i in c]
            return {idx(d) for d in product(*choices)}
        W=[]; pre=[]
        for c in rows:
            safe=set(range(K))-set.union(*(N[j] for j in c))
            row={i:var() for i in safe}; W.append(row); d={}
            for i,v in row.items():
                if i>=n: put([-v,use[i]])
            for i,ns in enumerate(N):
                opts=[row[j] for j in ns&safe]
                if len(opts)==1: d[i]=opts[0]
                elif opts:
                    d[i]=var(); put([-d[i]]+opts)
            pre.append(d)
        def oblig(v,c,i):
            ds={pre[k].get(i,0) for k in dest(tuple(sorted(c)))}
            if 0 in ds: put([-v])
            else:
                for w in ds:
                    if w!=v: put([-v,w])
        for c,row in zip(rows,W):
            for i,v in row.items(): oblig(v,c,i)
        watch=[((6,0,1),3),((0,1,2),4),((1,2,3),5),((1,0,7),S),((0,7,3),T)]
        ws=[W[idx(c)][i] for c,i in watch]
        @lru_cache(None)
        def mixrow(c,i):
            v=var(); oblig(v,c,i)
            if i>=n: put([-v,use[i]])
            return v
        def de(z): return z if z<n else ti[(z-n,2)]
        for side in (1,2):
            a,b=(1,0) if side==2 else (0,1)
            for z,P in hit[side].items():
                p=ti[z,1]; choices=[]
                for s,t in P:
                    s,t=de(s),de(t)
                    f=var(); choices.append(f)
                    if s>=n: put([-f,use[s]])
                    if t>=n: put([-f,use[t]])
                    put([-mixed,-f,mixrow((a,b,p),s)])
                    put([-mixed,-f,mixrow((a,p,3),t)])
                put([-witness,-use[p]]+choices)
        stages=[(1,0,0,0),(0,1,0,0),(1,1,0,0),(1,1,1,0),(1,1,1,1)]
        out=[]
        for flags in stages:
            ass=[g if b else -g for g,b in zip((budget,conf,witness,mixed),flags)]
            sat=sol.solve(assumptions=ass+ws)
            mask=None
            if not sat:
                core=ws[:]
                for w in ws:
                    rest=[v for v in core if v!=w]
                    if not sol.solve(assumptions=ass+rest): core=rest
                mask=sum(1<<i for i,w in enumerate(ws) if w in core)
            out.append((flags,sat,mask))
        return len(ty),[sum(map(len,hit[s].values())) for s in (2,1)],out
clock=monotonic()
for k,args in enumerate(seeds):
    print("seed",k,"types, amalgam options x/y, (flags,SAT,minimal watched mask)",
          check(*args),"sec",round(monotonic()-clock,1),flush=True)
```
