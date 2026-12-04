```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from collections import Counter, defaultdict
from functools import reduce, lru_cache
from operator import or_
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
def masks(A):
    U=set(range(1<<len(A)))
    for I in C(range(len(A)),5):
        S=sig(A,I)
        if S in F1:
            L=lifts(I); bad={L[z] for z in F1[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)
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
            if (s:=sum(parts[i] for i in bits(mask)))&136==136]
def check(A,H):
    n=len(A); Z=masks(A); out=((1<<n)-1)&~(64|A[6]|H)
    # Test the quantifier boundary: p touches r but NO opposite exclusive
    # does. Name q from the opposite side, fresh even if t is in H: only
    # t among the seven names could be such an exclusive and the side has >=2.
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not (h==1 and (z&out or z&11==9) or h==0 and z&H)]
    bad=defaultdict(int)
    for I in C(range(n),4):
        S=sig(A,I)
        if S not in F2: continue
        L=lifts(I); groups=defaultdict(list)
        for z in Z: groups[z&L[-1]].append(z)
        for a,b,e in F2[S]:
            for z in groups[L[a]]:
                for w in groups[L[b]]: bad[z,w]|=1<<e
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,n+len(ty))]
    named=[ns.copy() for ns in N[:n]]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        var=pool.id; put=sol.add_clause; one=var(); put([one])
        use=[one]*n+[var() for _ in ty]
        for i,(z,h) in enumerate(ty,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(ty,n):
                b=bad[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and b==3: put([-use[i],-use[j]])
                if not b&2: N[i].add(j)
        rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
        idx=lambda d:ix[tuple(sorted(d))]
        moves=[{idx(d) for d in product(*(named[i] for i in c))} for c in rows]
        safe=[set(range(len(N)))-set.union(*(N[j] for j in c)) for c in rows]
        W=[]; pre=[]
        for safeC in safe:
            row={i:var() for i in safeC}; W.append(row); d={}
            for i,v in row.items():
                if i>=n: put([-v,use[i]])
            for i,ns in enumerate(N):
                opts=[row[j] for j in ns&safeC]
                if len(opts)==1: d[i]=opts[0]
                elif opts:
                    d[i]=var(); put([-d[i]]+opts)
            pre.append(d)
        for M,row in zip(moves,W):
            for i,v in row.items():
                ds={pre[k].get(i,0) for k in M}
                if 0 in ds: put([-v])
                else:
                    for w in ds:
                        if w!=v: put([-v,w])
        for c,i in [((6,0,1),3),((0,1,2),4),((1,2,3),5)]: put([W[idx(c)][i]])
        # All additional touching x-exclusives also need both relay rows,
        # with replies anywhere and all moves returning cops to named vertices.
        @lru_cache(None)
        def mixed(c,i,p):
            if i<n:
                if i in N[p]: return None
            elif bad[ty[p-n][0],ty[i-n][0]]&1: return None
            v=var()
            if i>=n: put([-v,use[i]])
            M={idx((a,b,f)) for a,b,f in product(named[c[0]],named[c[1]],bits(ty[p-n][0]))}
            ds={pre[k].get(i,0) for k in M}
            if 0 in ds: put([-v])
            else:
                for w in ds: put([-v,w])
            return v
        for p,(z,h) in enumerate(ty,n):
            if h!=1 or z&11!=10: continue
            opts=[]
            for s in N[3]-N[0]-N[1]-{3,p}:
                vs=mixed((0,1),s,p)
                if vs is None: continue
                ends=[]
                for t in (N[s]&N[0])-N[1]-N[3]-{s,p,0}:
                    vt=mixed((1,3),t,p)
                    if vt is not None: ends.append(vt)
                if ends:
                    g=var(); opts.append(g); put([-g,vs]); put([-g]+ends)
            put([-use[p]]+opts)
        ans=[]
        for sx,sy in ((5,2),(4,3),(3,4),(2,5)):
            g=var()
            for s,b in ((2,sx),(1,sy)):
                b-=sum(A[i]&3==s for i in bits(H))
                L=[use[j] for j,(z,t) in enumerate(ty,n) if t==1 and z&3==s]
                if b<0: put([-g])
                else:
                    if b>0: put([-g,*L])
                    if b<len(L):
                        for cl in CardEnc.atmost(L,bound=b,vpool=pool).clauses: put([-g]+cl)
            ans.append(int(sol.solve(assumptions=[g])))
        return tuple(ans)

cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
for vm in (35,19,51):
    base=add(cycle,vm); detail=defaultdict(list)
    for qm in masks(base):
        if qm&75!=1: continue
        A=add(base,qm)
        for H in statuses(A): detail[check(A,H)].append((qm,H))
    print("one-sided touches, v mask",vm,"postfixed relaxation by oriented split",
          dict(detail),flush=True)
```
