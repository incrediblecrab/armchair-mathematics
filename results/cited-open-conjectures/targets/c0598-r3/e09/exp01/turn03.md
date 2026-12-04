```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from threading import Timer
from time import monotonic

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def paths(A,k,first=False):
    def go(v,rest,p):
        if len(p)==k:
            if p[0]<p[-1]: yield p
            return
        tail=rest&~A[v]&~(1<<v)
        for w in bits(A[v]&rest):
            yield from go(w,tail,p+(w,))
    for i in range(len(A)):
        yield from go(i,((1<<len(A))-1)^(1<<i),(i,))

def p6(A):
    return next(paths(A,6),None) is not None

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
R=tuple(m for m in range(1,64) if not p6(add(C,m)))
P=tuple(m for m in R if m.bit_count()==2)
@lru_cache(None)
def option(x,y):
    return sum(1<<e for e in (0,1) if not p6(add(add(C,x),y|(e<<6))))

# F: legal cop edges; take: robber locations immediately capturable per
# cop; B: robber edges. A representative does NOT capture its whole type.
def game(F,take,B,k=3):
    v=len(F); r=len(B); assert r<=32
    full=(1<<r)-1
    safe=np.array([full&~m for m in take],dtype=np.uint32)
    S=safe.reshape((v,)+(1,)*(k-1)).copy()
    for j in range(1,k):
        S=S&safe.reshape((1,)*j+(v,)+(1,)*(k-j-1))
    M=[list(bits(m|(1<<i))) for i,m in enumerate(F)]
    # Byte tables for robber's closed-neighborhood union.
    tabs=[]
    for base in range(0,r,8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            t[z]=t[z^b]|((B[i]|1<<i) if i<r else 0)
        tabs.append(np.array(t,dtype=np.uint32))
    rounds=0
    while S.all():
        U=tabs[0][S&255]
        for j,t in enumerate(tabs[1:],1): U|=t[(S>>(8*j))&255]
        for j in range(k):
            X=U.swapaxes(0,j)
            U=np.stack([np.bitwise_and.reduce(X[ds],axis=0) for ds in M]).swapaxes(0,j)
        T=S&U
        rounds+=1
        if np.array_equal(T,S): return False,rounds-1,S
        S=T
    return True,rounds,S

sym=[{m:sum(1<<((s*i+b)%6) for i in bits(m)) for m in R}
     for s in (-1,1) for b in range(6)]
def cycle_game(types):
    h=C
    for m in types: h=add(h,m)
    F=list(h); B=list(h)
    for i,j in combinations(range(len(types)),2):
        o=option(types[i],types[j])
        a,b=i+6,j+6
        if o==2: F[a]|=1<<b; F[b]|=1<<a
        if o&2: B[a]|=1<<b; B[b]|=1<<a
    take=[a|(1<<i) if i<6 else a for i,a in enumerate(F)]
    return game(F,take,B)[:2]

start=monotonic()
for n_extra in (0,1):
    seen=set(); ledger=Counter(); hard=[]
    for extras in combinations([m for m in R if m not in P],n_extra):
        for mask in range(1<<len(P)):
            t=tuple(sorted(extras+tuple(P[i] for i in bits(mask))))
            if t in seen: continue
            seen.update(tuple(sorted(g[m] for m in t)) for g in sym)
            w,dep=cycle_game(t)
            ledger[w,dep]+=1
            if not w: hard.append(t)
    print("C6, arbitrary multiplicities, distinct non-pair types",n_extra,
          "labeled/orbits",len(seen),sum(ledger.values()),
          "ledger (cop win, rounds)",sorted(ledger.items()),
          "first and smallest noncertified",hard[:1],min(hard,key=len,default=None),
          "seconds",round(monotonic()-start,1),flush=True)

# Independent biclique experiment: equality in the incidence-capacity
# bound fixes ALL within-side edges (absent), not merely cross edges.
# No assumption is made about the presence of C6 elsewhere.
def tight(n,d,a,b,seconds=28):
    h=a+b
    H=tuple((((1<<b)-1)<<a) if i<a else (1<<a)-1 for i in range(h))
    assert n==(d+1)*h-2*a*b
    A=H
    types=[]
    for i in range(h):
        for _ in range(d-H[i].bit_count()):
            A=add(A,1<<i); types.append(i)
    assert len(A)==n
    rows=range(h,n)
    vp=IDPool()
    edge={(i,j):vp.id(('e',i,j)) for i,j in combinations(rows,2)}
    def e(i,j): return edge[min(i,j),max(i,j)]
    solver=Solver(name='g4')
    for i in rows:
        L=[e(i,j) for j in rows if i!=j]
        solver.append_formula(CardEnc.atmost(L,d-1,vpool=vp,encoding=EncType.seqcounter).clauses)
    # Symmetry: sort the outside degrees within each singleton type
    # indirectly by lexicographically ordering adjacency to OTHER types.
    for i,j in zip(range(h,n-1),range(h+1,n)):
        if types[i-h]!=types[j-h]: continue
        pref=None
        for z in rows:
            if types[z-h]==types[i-h]: continue
            u,v=e(i,z),e(j,z)
            solver.add_clause(([] if pref is None else [-pref])+[u,-v])
            p=vp.id()
            solver.add_clause(([] if pref is None else [-pref])+[-u,-v,p])
            solver.add_clause(([] if pref is None else [-pref])+[u,v,p])
            pref=p
    # Necessary trace-game test with actual outside vertices. Guards are
    # restricted to the anchor, but move simultaneously, pass or coincide.
    triples=list(combinations_with_replacement(range(h),3)); idx={t:i for i,t in enumerate(triples)}
    safe=[]; state=[]; reply=[]
    for k,t in enumerate(triples):
        killed=sum(1<<i for i in set(t))
        for i in t: killed|=A[i]
        safe.append(tuple(i for i in range(n) if not(killed>>i&1)))
        state.append({i:vp.id(('s',k,i)) for i in safe[k]})
        solver.add_clause(list(state[k].values()))
        rr=[]
        for i in range(n):
            terms=[]
            for j,s in state[k].items():
                if i==j or A[i]>>j&1:
                    terms.append(s)
                elif min(i,j)>=h:
                    z=vp.id(); terms.append(z)
                    solver.add_clause([-z,s]); solver.add_clause([-z,e(i,j)])
            rr.append(terms)
        reply.append(rr)
    for k,t in enumerate(triples):
        ds={idx[tuple(sorted(q))] for q in product(*(list(bits(H[i]|1<<i)) for i in t))}
        for l in ds:
            for i,s in state[k].items(): solver.add_clause([-s]+reply[l][i])
    # At least four undominated vertices per guard pair, and at least one
    # per triple. Nonanchor guards are allowed in these necessary conditions.
    for size,need in ((2,4),(3,1)):
        for t in combinations(range(n),size):
            if max(t)<h: continue
            W=[]
            for i in range(n):
                if i in t or any(A[j]>>i&1 for j in t): continue
                cond=[-e(i,j) for j in t if min(i,j)>=h]
                if not cond:
                    need_here=False
                    W.append(True)
                elif len(cond)==1: W.append(cond[0])
                else:
                    z=vp.id()
                    for q in cond: solver.add_clause([-z,q])
                    W.append(z)
            left=need-sum(q is True for q in W)
            if left>0:
                lits=[q for q in W if q is not True]
                if left==1: solver.add_clause(lits)
                elif len(lits)<left: solver.add_clause([])
                else: solver.append_formula(CardEnc.atleast(lits,left,vpool=vp,encoding=EncType.seqcounter).clauses)
    # Lazy exact P6 checks; block the induced pattern on its six vertices,
    # not just the particular complete graph returned by SAT.
    t0=monotonic(); models=0; cuts=0
    timer=Timer(seconds,solver.interrupt); timer.daemon=True; timer.start()
    try:
        while monotonic()-t0<seconds:
            ans=solver.solve_limited(expect_interrupt=True)
            if ans is not True:
                print("biclique",n,d,(a,b),"UNSAT" if ans is False else "budget",
                      "models/P6 cuts",models,cuts,flush=True)
                return
            models+=1
            model=solver.get_model(); G=list(A)
            for (i,j),q in edge.items():
                if model[q-1]>0: G[i]|=1<<j; G[j]|=1<<i
            bad=list(paths(G,6))
            if bad:
                for p in bad:
                    solver.add_clause([(-e(i,j) if G[i]>>j&1 else e(i,j))
                                       for i,j in combinations(p,2) if min(i,j)>=h])
                cuts+=len(bad)
                continue
            take=[m|1<<i for i,m in enumerate(G)]
            win,rounds,S=game(G,take,G)
            print("P6-free anchor-game survivor",n,d,(a,b),"unrestricted",win,rounds,
                  "adjacency masks",G,"P5/P6",sum(1 for _ in paths(G,5)),len(bad),flush=True)
            if not win:
                # The relation is rebuilt from the stated adjacency by these
                # exact iterations; verify every placement and simultaneous move.
                triple=list(combinations_with_replacement(range(n),3))
                print("closed triple relation sizes",len(triple),sum(int(S[t]).bit_count() for t in triple),
                      "min",min(int(S[t]).bit_count() for t in triple),flush=True)
            return
        print("biclique",n,d,(a,b),"budget",models,cuts,flush=True)
    finally:
        timer.cancel(); solver.delete()

for n,d,a,b in ((24,6,3,3),(24,6,4,4),(23,5,1,5),(22,5,2,5)):
    if n==(d+1)*(a+b)-2*a*b:
        tight(n,d,a,b)
```
