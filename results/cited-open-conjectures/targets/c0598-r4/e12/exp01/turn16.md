```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter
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

@lru_cache(None)
def masks(A):
    U=set(range(1<<len(A)))
    for I in C(range(len(A)),5):
        S=sig(A,I)
        if S in F1:
            L=lifts(I); bad={L[z] for z in F1[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)

def domains(A,H,pred):
    n=len(A); Z=masks(A); out=((1<<n)-1)&~(64|A[6]|H)
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not(h==0 and z&H or h==1 and z&out) and pred(z,h)]
    bad=defaultdict(int)
    for I in C(range(n),4):
        S=sig(A,I)
        if S not in F2: continue
        L=lifts(I); d=defaultdict(list)
        for z in Z: d[z&L[-1]].append(z)
        for a,b,e in F2[S]:
            for z in d[L[a]]:
                for w in d[L[b]]: bad[z,w]|=1<<e
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,n+len(ty))]
    incompatible=[]
    for i,(z,h) in enumerate(ty,n):
        for j in bits(z): N[i].add(j); N[j].add(i)
        for j,(w,g) in enumerate(ty,n):
            v=bad[z,w]|(2 if {g,h}=={0,1} else 0)
            if i<j and v==3: incompatible.append((i,j))
            if not v&2: N[i].add(j)
    return ty,N,incompatible

def audit(A,H,watch,pred,known):
    # For an actual root surviving h deletions, the first and second
    # robber replies can be chosen to survive h-1 and h-2, respectively.
    # Return the first impossible h; '+' denotes a previously postfixed branch.
    n=len(A); ty,N,forbid=domains(A,H,pred); K=len(N)
    rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
    idx=lambda d:ix[tuple(sorted(d))]
    moves=[{idx(d) for d in product(*(bits(A[i]|1<<i) for i in c))} for c in rows]
    safe=[set(range(K))-set.union(*(N[j] for j in c)) for c in rows]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        var=pool.id; put=sol.add_clause; one=var(); put([one])
        use=[one]*n+[var() for _ in ty]
        for i,j in forbid: put([-use[i],-use[j]])
        gates={}
        for sx,sy in known:
            guard=gates[sx,sy]=var()
            for s,b in ((2,sx),(1,sy)):
                b-=sum(A[i]&3==s for i in bits(H))
                L=[use[j] for j,(z,t) in enumerate(ty,n) if t==1 and z&3==s]
                if b<0: put([-guard])
                elif len(L)>b:
                    for cl in CardEnc.atmost(L,bound=b,vpool=pool).clauses: put([-guard]+cl)
        @lru_cache(None)
        def state(c,i,h):
            if i not in safe[c]: return -one
            if h==0: return use[i]
            deps={reply(m,i,h-1) for m in moves[c]}|{use[i]}
            if -one in deps: return -one
            deps.discard(one)
            if not deps: return one
            if len(deps)==1: return next(iter(deps))
            v=var()
            for u in deps: put([-v,u])
            return v
        @lru_cache(None)
        def reply(m,i,h):
            opts={state(m,j,h) for j in N[i]&safe[m]}
            if one in opts: return one
            opts.discard(-one)
            if not opts: return -one
            if len(opts)==1: return next(iter(opts))
            v=var(); put([-v,*opts]); return v
        result={}
        for h in range(2,8):
            w=[state(idx(c),i,h-offset) for c,i,offset in watch]
            for split,live in known.items():
                if split in result: continue
                sat=sol.solve(assumptions=[gates[split],*w])
                if live:
                    assert sat
                    result[split]='+'
                elif not sat: result[split]=h
            if len(result)==len(known): break
        state.cache_clear(); reply.cache_clear()
        return {s:result.get(s,'>7') for s in known}

def statuses(A):
    rem=((1<<len(A))-1)&~(64|A[6]); parts=[]
    while rem:
        h=rem&-rem
        while True:
            k=h|rem&reduce(or_,(A[i] for i in bits(h)),0)
            if k==h: break
            h=k
        parts.append(h); rem^=h
    return [s for mask in range(1<<len(parts)) if (s:=sum(parts[i] for i in bits(mask)))&8]
def choices(A,on,off):
    for i,z in enumerate(A):
        if not (1<<i)&(on|off) and z&on==on and not z&off: yield A,i
    for z in masks(A):
        if z&on==on and not z&off: yield add(A,z),len(A)

cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
w0=[((6,0,1),3,0),((0,1,2),4,1),((1,2,3),5,2)]
splits=((5,2),(4,3),(3,4),(2,5))
clock=monotonic()
for vm in (35,19,51):
    base=add(cycle,vm); ct={x:Counter() for x in splits}
    for qm in masks(base):
        if qm&75!=9: continue
        A=add(base,qm)
        for H in statuses(A):
            known={z:vm==51 and (qm in (41,45,57,61) and z in ((4,3),(3,4))
                                  or qm in (57,61) and z==(2,5)) for z in splits}
            for z,h in audit(A,H,w0,lambda z,t:True,known).items(): ct[z][h]+=1
    print("I vm",vm,"first impossible root-depth by split",ct,"sec",round(monotonic()-clock,1),flush=True)

base=add(cycle,51)
live={(45,4,8,(118,)),(45,8,9,(104,374)),(45,8,9,(120,374)),(57,8,9,(124,374))}
for qm in (41,45,57,61):
    A=add(base,qm); ct=Counter()
    for B,S in choices(A,8|64,3|128):
        for D,T in choices(B,(1<<S)|2|4|64,1|128|8):
            key=(qm,S,T,tuple(D[j]&((1<<j)-1) for j in range(8,len(D))))
            pred=lambda z,h:not(h==1 and z&8 and
                                 ((z&3==1 and not z&32) or (z&3==2 and not z&(1<<T))))
            w=w0+[((0,1,7),S,1),((0,7,3),T,2)]
            ct[audit(D,140,w,pred,{(4,3):key in live})[(4,3)]]+=1
    print("II qm",qm,"first impossible root-depth",ct,"sec",round(monotonic()-clock,1),flush=True)
```
