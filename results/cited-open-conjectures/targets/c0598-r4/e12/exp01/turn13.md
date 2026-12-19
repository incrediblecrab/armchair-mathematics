```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict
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
def run(q,L,S,T,hitX,hitY):
    A=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
    for z in (51,q,*L): A=add(A,z)
    n=len(A); Z=masks(A); ban=badpairs(A,Z)
    hit={2:set(hitX),1:set(hitY)}
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not (h==0 and z&140)
        and not (h==1 and z&8 and z&3 in (1,2) and z not in hit[z&3])]
    K=n+len(ty); nb=[set(bits(a|1<<j)) for j,a in enumerate(A)]
    N=[set(v) for v in nb]+[{i} for i in range(n,K)]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        var=pool.id; put=sol.add_clause
        ONE=var(); put([ONE])
        use=[ONE]*n+[var() for _ in ty]
        for i,(z,h) in enumerate(ty,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(ty,n):
                b=ban[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and b==3: put([-use[i],-use[j]])
                if not b&2: N[i].add(j)
        for s,b in ((1,2),(2,3)):
            V=[use[i] for i,(z,h) in enumerate(ty,n) if h==1 and z&3==s]
            for cl in CardEnc.atmost(V,bound=b,vpool=pool).clauses: put(cl)
        rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
        idx=lambda d:ix[tuple(sorted(d))]
        moves=[{idx(d) for d in product(*(nb[i] for i in c))} for c in rows]
        safe=[set(range(K))-set.union(*(N[j] for j in c)) for c in rows]
        # Independent, finite-horizon encoding: a reply at depth d
        # only consults positions at depth d-1, never its own layer.
        @lru_cache(None)
        def state(c,i,d):
            if i not in safe[c]: return -ONE
            if d==0: return use[i]
            deps={reply(m,i,d-1) for m in moves[c]}|{use[i]}
            if -ONE in deps: return -ONE
            deps.discard(ONE)
            if not deps: return ONE
            if len(deps)==1: return next(iter(deps))
            v=var()
            for u in deps: put([-v,u])
            return v
        @lru_cache(None)
        def reply(m,i,d):
            vs={state(m,j,d) for j in N[i]&safe[m]}
            if ONE in vs: return ONE
            vs.discard(-ONE)
            if not vs: return -ONE
            if len(vs)==1: return next(iter(vs))
            v=var(); put([-v,*vs]); return v
        watch=[(idx(c),i) for c,i in [((6,0,1),3),((0,1,2),4),((1,2,3),5),
                                       ((0,1,7),S),((0,7,3),T)]]
        for d in range(6):
            w=[state(c,i,d) for c,i in watch]
            sat=sol.solve(assumptions=w)
            print("seed",q,L,"horizon",d,"joint",sat,
                  "single-state feasible",tuple(sol.solve(assumptions=[u]) for u in w),
                  "seconds",round(monotonic()-clock,1),flush=True)
            if not sat: break

clock=monotonic()
run(45,(118,),4,8,[286,318,394,398,426,430],[45,173,185,301,429,441])
run(45,(104,374),8,9,[650,654,670,682,686,702,798,830],[45,173,429,441,557,685,941,953])
run(45,(120,374),8,9,[650,654,666,670,682,686,698,702,798,830],
    [45,173,301,429,441,557,685,813,941,953])
run(57,(124,374),8,9,[654,670,686,702,778,782,794,798,810,814,826,830],
    [57,173,185,313,429,441,569,685,697,825,941,953])
```
