```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def ids(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m -= z

@lru_cache(None)
def cuts(n,k):
    full = (1<<n)-1
    cr = []
    for S in combinations(range(n),k-1):
        live = full ^ sum(1<<i for i in S)
        l = (live-1)&live
        while l:
            r = live^l
            if min(l.bit_count(),r.bit_count()) >= 2:
                cr.append((l,r))
            l = (l-1)&live
    return cr

def qtypes(a,b,t,q):
    fixed = {(i,i) for i in range(t)}
    free = sorted(set((i,j) for i in range(a) for j in range(b))-fixed)
    seen = set()
    for E in combinations(free,q-t):
        Q = fixed.union(E)
        # Bipartite canonical form component by component (preserve colors).
        r = [sum(1<<j for i,j in Q if i==x) for x in range(a)]
        c = [sum(1<<i for i,j in Q if j==y) for y in range(b)]
        sig = [(0,1,())]*sum(v==0 for v in c)
        left = (1<<a)-1
        while left:
            A = left&-left
            B = 0
            while True:
                for x in ids(A): B |= r[x]
                U = A
                for y in ids(B): U |= c[y]
                if U==A: break
                A=U
            left ^= A
            form = min(tuple(sorted(sum(((r[x]>>j)&1)<<i for i,j in enumerate(order))
                                    for x in ids(A))) for order in permutations(ids(B)))
            sig.append((A.bit_count(),B.bit_count(),form))
        key = tuple(sorted(sig))
        if key not in seen:
            seen.add(key)
            yield Q

def solve(n,k,a,b,Q,seconds):
    p=n-a-b
    t=max(0,k-p)
    q=len(Q)
    X=set(range(a))
    Y=set(range(a,a+b))
    V=set(range(n))
    F=(1<<n)-1
    xm=(1<<a)-1
    ym=((1<<b)-1)<<a
    pool=IDPool()
    d={(i,j):pool.id(('a',i,j)) for i in range(n) for j in range(n) if i!=j}
    H={(i,j):v for (i,j),v in d.items() if i not in X and j not in Y}
    B={(i,a+j) for i,j in Q}
    qr=[sum(1<<j for u,j in B if u==i) for i in range(a)]
    qc=[sum(1<<i for i,v in B if v==j) for j in sorted(Y)]
    possible={e:v for e,v in d.items() if not (e[0] in X and e[1] in Y) or e in B}
    C=[]
    def card(v,lo,hi):
        v=list(v)
        if lo>hi or lo>len(v) or hi<0:
            C.append([]);return
        if lo>0: C.extend(CardEnc.atleast(v,bound=lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi<len(v): C.extend(CardEnc.atmost(v,bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in X:
        for j in Y:
            C.append([d[i,j] if (i,j) in B else -d[i,j]])
    hmax=n+p-1
    hmin=q+k*p+b+p
    surplus=hmax-q-k*p
    card(H.values(),hmin,hmax)
    for i in range(n):
        card((v for (x,y),v in possible.items() if x==i),k+(i not in X),
             k if i in X else k+1+surplus-(b+p))
        card((v for (x,y),v in possible.items() if y==i),k+(i not in Y),
             k if i in Y else k+1+surplus-(a+p))
    def lex(f,g):
        eq=None
        for u,v in zip(f,g):
            if u==v:continue
            prefix=[] if eq is None else [-eq]
            C.append(prefix+[-u,v])
            w=pool.id()
            C.append(prefix+[-u,-v,w])
            C.append(prefix+[u,v,w])
            eq=w
    for i,j in combinations(sorted(X),2):
        if qr[i]==qr[j]:
            lex([H[x,i] for x in sorted(V-X)],[H[x,j] for x in sorted(V-X)])
    for i,j in combinations(sorted(Y),2):
        if qc[i-a]==qc[j-a]:
            lex([H[i,x] for x in sorted(V-Y)],[H[j,x] for x in sorted(V-Y)])
    # Invariant ordering under simultaneous relabelling of isolated Q-edge components.
    single=[j for i,j in sorted(B) if qr[i].bit_count()==qc[j-a].bit_count()==1]
    hr={i:[v for (u,j),v in H.items() if u==i] for i in single}
    for i,j in zip(single,single[1:]):
        card(hr[i]+[-v for v in hr[j]],0,len(hr[j]))
    for i,u in combinations(sorted(V-X),2):
        cc=[j for j in sorted(V-Y) if (i,j) in H and (u,j) in H]
        for j,v in combinations(cc,2):
            C.append([-H[i,j],-H[u,j],-H[i,v],-H[u,v]])
    # A common t-matching of Y->X, required by deleting P and a minimum cover.
    T={(i,j):pool.id() for i in Y for j in X}
    card(T.values(),t,t)
    for e,z in T.items(): C.append([-z,H[e]])
    for i in Y: card((T[i,j] for j in X),0,1)
    for j in X: card((T[i,j] for i in Y),0,1)
    witnesses=defaultdict(list)
    markL=defaultdict(list)
    markR=defaultdict(list)
    for l,r in cuts(n,k):
        U=l&~xm
        W=r&~ym
        if not U or not W:continue
        if l.bit_count()==2 and U.bit_count()>1:continue
        if r.bit_count()==2 and W.bit_count()>1:continue
        if any(qr[i]&r or W.bit_count()>a+p-1-k+qr[i].bit_count() for i in ids(l&xm)):continue
        if any(U.bit_count()>b+p-1-k+qc[j-a].bit_count() for j in ids(r&ym)):continue
        # A shape has at most one heavy crossing. Reuse its light-zero guard.
        heavy=[(i,j) for i in ids(U) for j in ids(W)]
        light=[v for (i,j),v in possible.items() if (i,j) not in H and l>>i&1 and r>>j&1]
        shape=pool.id()
        for v in light: C.append([-shape,-v])
        pure=not (l&~ym or r&~xm)
        for e in heavy:
            z=pool.id()
            witnesses[e].append(z)
            C.append([-z,shape])
            C.append([-z,H[e]])
            if pure:C.append([-z,T[e]])
            for f in heavy:
                if f!=e:C.append([-z,-H[f]])
            for i in ids(l):markL[e,i].append(z)
            for j in ids(r):markR[e,j].append(z)
    for e,v in H.items(): C.append([-v]+witnesses[e])
    for marks,sameend in ((markL,1),(markR,0)):
        groups=defaultdict(list)
        for (e,i),zs in marks.items():
            w=pool.id()
            for z in zs:C.append([-z,w])
            groups[e[sameend],i].append(w)
        for g in groups.values():card(g,0,1)
    # All intact cuts, simplified by the fixed Q. Singleton sides are
    # already covered by the degree constraints. Only minimal clauses matter.
    for l,r in cuts(n,k):
        if any(qr[i]&r for i in ids(l&xm)): continue
        C.append([v for (i,j),v in possible.items() if l>>i&1 and r>>j&1])
    start=monotonic()
    with Solver(name='cadical195',bootstrap_with=C) as s:
        # CaDiCaL conflict budgets are supported; use a wall timer instead
        # on Glucose if this build lacks cooperative interruption on CaDiCaL.
        s.conf_budget(max(1000,int(seconds*1250)))
        result=s.solve_limited()
        if result:
            model=set(s.get_model())
            arcs=sorted(e for e,v in d.items() if v in model)
            print('SAT candidate',n,k,arcs,flush=True)
            return 'SAT',round(monotonic()-start,2)
    return ('UNSAT' if result is False else 'UNKNOWN'),round(monotonic()-start,2)

jobs=[(8,3),(9,3),(10,4),(11,4),(12,5),(10,3),(11,3)]
for n,k in jobs:
    for a in range(k+1,n+1):
        for b in range(a,n-a+1):
            p=n-a-b
            t=max(0,k-p)
            for q in range(t,a-(k-1)*p):
                for idx,Q in enumerate(qtypes(a,b,t,q)):
                    answer,timing=solve(n,k,a,b,Q,6)
                    print((n,k,a,b,p,q,idx),answer,timing,flush=True)
                    if answer=='SAT': raise SystemExit
```
