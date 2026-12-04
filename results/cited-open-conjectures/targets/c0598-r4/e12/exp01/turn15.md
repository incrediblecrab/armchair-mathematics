```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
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
@lru_cache(None)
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
def statuses(A):
    rem=((1<<len(A))-1)&~(64|A[6]); parts=[]
    while rem:
        h=rem&-rem
        while True:
            k=h|rem&reduce(or_,(A[i] for i in bits(h)),0)
            if k==h: break
            h=k
        parts.append(h); rem^=h
    return [s for mask in range(1<<len(parts))
            if (s:=sum(parts[i] for i in bits(mask)))&8]
def choices(A,on,off):
    for i,z in enumerate(A):
        if not (1<<i)&(on|off) and z&on==on and not z&off: yield A,i
    for z in masks(A):
        if z&on==on and not z&off: yield add(A,z),len(A)

rootwatch=[((6,0,1),3),((0,1,2),4),((1,2,3),5)]
# Independent simplification test. No mixed cop positions, no witness
# requirements on unnamed types. Can the three passes be reproduced
# with the same named-only joint deletion throughout?
def audit(A,H,watch,sizes,pred):
    n=len(A); Z=masks(A); ban=badpairs(A,Z); out=((1<<n)-1)&~(64|A[6]|H)
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not(h==0 and z&H or h==1 and z&out) and pred(z,h)]
    K=n+len(ty); named=[set(bits(a|1<<j)) for j,a in enumerate(A)]
    N=[set(v) for v in named]+[{i} for i in range(n,K)]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        var=pool.id; put=sol.add_clause; use=[0]*n+[var() for _ in ty]
        for i,(z,h) in enumerate(ty,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(ty,n):
                b=ban[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and b==3: put([-use[i],-use[j]])
                if not b&2: N[i].add(j)
        rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
        idx=lambda d:ix[tuple(sorted(d))]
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
        for c,row in zip(rows,W):
            moves={idx(d) for d in product(*(named[j] for j in c))}
            for i,v in row.items():
                deps={pre[k].get(i,0) for k in moves}
                if 0 in deps: put([-v])
                else:
                    for w in deps:
                        if w!=v: put([-v,w])
        for c,i in watch: put([W[idx(c)][i]])
        ans=[]
        for sx,sy in sizes:
            guard=var()
            for s,b in ((2,sx),(1,sy)):
                b-=sum(A[i]&3==s for i in bits(H))
                L=[use[j] for j,(z,h) in enumerate(ty,n) if h==1 and z&3==s]
                if b<0: put([-guard])
                elif len(L)>b:
                    for cl in CardEnc.atmost(L,bound=b,vpool=pool).clauses: put([-guard]+cl)
            ans.append(sol.solve(assumptions=[guard]))
        return tuple(map(int,ans))

cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
clock=monotonic()
for vm in (35,19,51):
    base=add(cycle,vm)
    by=defaultdict(list)
    for qm in masks(base):
        if qm&75!=9: continue
        A=add(base,qm)
        for H in statuses(A):
            ans=audit(A,H,rootwatch,[(5,2),(4,3),(3,4),(2,5)],lambda z,h:True)
            by[ans].append((qm,H))
    print("stage I vm",vm,dict(by),"sec",round(monotonic()-clock,1),flush=True)

base=add(cycle,51)
for qm in (41,45,57,61):
    A=add(base,qm); sat=[]; count=0
    for B,S in choices(A,8|64,3|128):
        for D,T in choices(B,(1<<S)|2|4|64,1|128|8):
            assert statuses(D)==[140]
            pred=lambda z,h: not(h==1 and z&8 and
                                 ((z&3==1 and not z&32) or (z&3==2 and not z&(1<<T))))
            w=rootwatch+[((0,1,7),S),((0,7,3),T)]
            ok,=audit(D,140,w,[(4,3)],pred)
            if ok: sat.append((S,T,[D[j]&((1<<j)-1) for j in range(8,len(D))]))
            count+=1
    print("stage II qm",qm,"examined",count,"survivors",sat,
          "sec",round(monotonic()-clock,1),flush=True)
```
