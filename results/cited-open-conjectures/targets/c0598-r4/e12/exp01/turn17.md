```python
from itertools import combinations as C, combinations_with_replacement as CR, product
from functools import lru_cache
from collections import defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def path6(A):
    def dfs(u,avail,left):
        if not left: return True
        return any(dfs(i,avail&~(A[u]|1<<i),left-1) for i in bits(A[u]&avail))
    return any(dfs(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))
def seed(q,L):
    A=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
    for m in (51,q,*L): A=add(A,m)
    return A
seeds=[(seed(q,L),s,t) for q,L,s,t in
       [(45,(118,),4,8),(45,(104,374),8,9),(45,(120,374),8,9),(57,(124,374),8,9)]]

# One-vertex obstructions depend only on a five-subset and the restriction
# of the new mask to it. For pairs the corresponding subset has size four.
def induce(A,I):
    return tuple(sum((A[j]>>i&1)<<k for k,i in enumerate(I)) for j in I)
@lru_cache(None)
def bad1(B):
    return frozenset(i for i in range(32) if path6(add(B,i)))
@lru_cache(None)
def bad2(B):
    return [(u,v,e) for u,v,e in product(range(16),range(16),range(2))
            if path6(add(add(B,u),v|(e<<4)))]
@lru_cache(None)
def lift(I):
    return [sum(1<<j for i,j in enumerate(I) if z>>i&1) for z in range(1<<len(I))]
@lru_cache(maxsize=4096)
def masks(A):
    Z=set(range(1<<len(A)))
    for I in C(range(len(A)),5):
        bad=bad1(induce(A,I))
        if bad:
            L=lift(I); reject={L[b] for b in bad}
            Z={z for z in Z if z&L[-1] not in reject}
    return sorted(Z)

# For each additional touching vertex, retain its mask iff a fresh or reused
# pair of replies can realize one of the four paired templates with the
# already fixed opposite relay, in a single P6-free induced subgraph.
def possible(A,S,T,side):
    keep=set(); n=len(A)
    for B,U,V in seeds:
        orig=(6,1,0,3)+((7,U,V) if side==2 else (2,4,5))
        image=(6,1,0,3)+((7,S,T) if side==2 else (2,4,5))
        if induce(B,orig)!=induce(A,image): continue
        roles=(2,4,5) if side==2 else (7,U,V)
        def walk(D,mp,k):
            if k==3:
                keep.add(D[mp[roles[0]]]&((1<<n)-1)); return
            u=roles[k]
            if u in mp: walk(D,mp,k+1); return
            known=sum(1<<j for j in mp.values())
            need=sum(1<<j for i,j in mp.items() if B[i]>>u&1)
            if k:
                for j,a in enumerate(D):
                    if not (known>>j)&1 and a&known==need:
                        walk(D,{**mp,u:j},k+1)
            for z in masks(D):
                if z&known==need: walk(add(D,z),{**mp,u:len(D)},k+1)
        walk(A,dict(zip(orig,image)),0)
    return keep

def test(A,S,T):
    n=len(A); Z=masks(A); H=140
    assert (1<<n)-1 & ~(64|A[6]) == H
    good={k:possible(A,S,T,k) for k in (1,2)}
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not(h==0 and z&H or h==1 and z&8 and z&3 in (1,2) and z not in good[z&3])]
    K=n+len(ty); bans=defaultdict(int)
    for I in C(range(n),4):
        bad=bad2(induce(A,I))
        if not bad: continue
        L=lift(I); groups=defaultdict(list)
        for z in Z: groups[z&L[-1]].append(z)
        for a,b,e in bad:
            for z in groups[L[a]]:
                for w in groups[L[b]]: bans[z,w]|=1<<e
    N=[set(bits(a|1<<j)) for j,a in enumerate(A)]+[{i} for i in range(n,K)]
    named=[ns.copy() for ns in N[:n]]
    pool=IDPool()
    with Solver(name='cadical195') as sol:
        var=pool.id; put=sol.add_clause; one=var(); put([one])
        use=[one]*n+[var() for _ in ty]
        for i,(z,h) in enumerate(ty,n):
            for j in bits(z): N[i].add(j); N[j].add(i)
            for j,(w,g) in enumerate(ty,n):
                b=bans[z,w]|(2 if {g,h}=={0,1} else 0)
                if i<j and b==3: put([-use[i],-use[j]])
                if not b&2: N[i].add(j)
        for side,cap in ((2,3),(1,2)):
            V=[use[i] for i,(z,h) in enumerate(ty,n) if h==1 and z&3==side]
            for cl in CardEnc.atmost(V,bound=cap,vpool=pool).clauses: put(cl)
        rows=list(CR(range(n),3)); ix={c:k for k,c in enumerate(rows)}
        idx=lambda d:ix[tuple(sorted(d))]
        moves=[{idx(d) for d in product(*(named[i] for i in c))} for c in rows]
        safe=[set(range(K))-set.union(*(N[j] for j in c)) for c in rows]
        @lru_cache(None)
        def state(c,i,d):
            if i not in safe[c]: return -one
            if not d: return use[i]
            deps={reply(m,i,d-1) for m in moves[c]}|{use[i]}
            if -one in deps: return -one
            deps.discard(one)
            if not deps: return one
            if len(deps)==1: return next(iter(deps))
            v=var()
            for u in deps: put([-v,u])
            return v
        @lru_cache(None)
        def reply(m,i,d):
            opts={state(m,j,d) for j in safe[m]&N[i]}
            if one in opts: return one
            opts.discard(-one)
            if not opts: return -one
            if len(opts)==1: return next(iter(opts))
            v=var(); put([-v,*opts]); return v
        watch=[(idx(c),i,offset) for c,i,offset in
               [((6,0,1),3,0),((0,1,2),4,1),((1,2,3),5,2),
                ((0,1,7),S,1),((0,7,3),T,2)]]
        for h in range(2,7):
            w=[state(c,i,h-off) for c,i,off in watch]
            sat=sol.solve(assumptions=w)
            if not sat:
                cores=[]
                for k in range(1,6):
                    for I in C(range(5),k):
                        m=sum(1<<j for j in I)
                        if any(m&b==b for b in cores): continue
                        if not sol.solve(assumptions=[w[j] for j in I]): cores.append(m)
                return (len(good[2]),len(good[1])),len(ty),h,cores
        return "still feasible at 6"
clock=monotonic()
for k,args in enumerate(seeds):
    print("seed",k,"(allowed x/y touch masks, anonymous types, first impossible staggered root depth, minimal inconsistent watch masks)",
          test(*args),"seconds",round(monotonic()-clock,1),flush=True)
```
