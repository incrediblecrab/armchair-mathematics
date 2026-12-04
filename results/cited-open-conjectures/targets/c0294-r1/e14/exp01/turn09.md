```python
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver

def probe(P,Q,seconds=26):
    n=P+Q
    A=tuple(range(P)); B=tuple(range(P,n))
    succ=A[1:]+A[:1]+B[1:]+B[:1]
    pred=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    s=Solver(name="cadical195")
    add=s.add_clause
    def e(i,j): return 1+i*n+j
    v=n*n
    def new():
        nonlocal v
        v+=1
        return v
    def mat(X,Y): return {(i,j):new() for i in X for j in Y}
    miss={}
    for i,j in combinations(range(n),2):
        a,b,c=e(i,j),e(j,i),new()
        miss[i,j]=c
        add([a,b,c]);add([-a,-b]);add([-a,-c]);add([-b,-c])
    for i,j,k in combinations(range(n),3):
        a,b,c=miss[i,j],miss[j,k],miss[i,k]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n): add([e(i,succ[i])])
    for i in A:
        for j in B: add([-e(i,succ[j]),-e(j,succ[i])])
    # In the bipartite tail-exchange graph every directed four-cycle merges
    # the two factor cycles. Encode directed two-step reachability on A.
    step=mat(A,A)
    for i in A:
        for h in A:
            if i==h: continue
            if i<h: add([-step[i,h],-step[h,i]])
            for j in B:
                add([-e(i,succ[j]),-e(j,succ[h]),step[i,h]])

    def paths(X):
        full,short=mat(X,X),mat(X,X)
        # Reorder intact directed segments of X. Encode endpoint pairs of
        # spanning paths, or paths leaving one cycle shorter than min(P,Q).
        for i in X: add([full[succ[i],i]])
        for m in (2,3,4):
            pats=[p for p in permutations(range(m))
                  if all(b!=(a+1)%m for a,b in zip(p,p[1:]))]
            for cuts in combinations(X,m):
                starts=tuple(succ[i] for i in cuts)
                ends=cuts[1:]+cuts[:1]
                for p in pats:
                    links=[(ends[a],starts[b]) for a,b in zip(p,p[1:])]
                    if any(i==j or succ[j]==i for i,j in links): continue
                    add([-e(i,j) for i,j in links]+[full[starts[p[0]],ends[p[-1]]]])
        for t,first in enumerate(X):
            for m in range(3,min(P,Q)):
                last=X[(t+m-1)%len(X)]
                rest=tuple(X[(t+m+i)%len(X)] for i in range(len(X)-m))
                add([-e(last,first),short[rest[0],rest[-1]]])
                # Split the remainder into two intervals and exchange them.
                if len(rest)>1 and succ[rest[0]]!=rest[-1]:
                    for i,j in zip(rest,rest[1:]):
                        add([-e(last,first),-e(rest[-1],rest[0]),short[j,i]])
        return full,short
    fA,sA=paths(A); fB,sB=paths(B)
    for left,right in ((fA,fB),(sA,fB),(fA,sB)):
        enter,exit=mat(A,B),mat(A,B)
        for i in A:
            for j in B:
                for h in A: add([-left[i,h],-e(h,j),enter[i,j]])
                for h in B: add([-right[j,h],-e(h,i),exit[i,j]])
                add([-enter[i,j],-exit[i,j]])

    add([e(A[0],B[0])]);add([e(A[1],B[-1])])
    # Hamilton oracle: a returned cycle gives an improving exchange on
    # every simultaneous rotation of its pattern, not just the found model.
    h=Solver(name="cadical195")
    for i in range(n):
        for row in ([e(i,j) for j in range(n) if i!=j],
                    [e(j,i) for j in range(n) if i!=j]):
            h.add_clause(row)
            for x,y in combinations(row,2): h.add_clause([-x,-y])
    def find_cycle(M):
        ban=[-e(i,j) for i in range(n) for j in range(n) if i!=j and e(i,j) not in M]
        while h.solve(assumptions=ban):
            H=set(h.get_model())
            f=[next(j for j in range(n) if i!=j and e(i,j) in H) for i in range(n)]
            seen=set(); cs=[]
            for i in range(n):
                if i in seen: continue
                C=[]
                while i not in seen:
                    seen.add(i);C.append(i);i=f[i]
                cs.append(C)
            if len(cs)==1: return [(i,j) for i,j in enumerate(f) if j!=succ[i]]
            for C in cs: h.add_clause([-e(i,f[i]) for i in C])
        return None
    clocks=monotonic(); blocked=0; unsat=0; unknown=0; stuck=0
    rotations=[[(i+a)%P if i<P else P+(i-P+b)%Q for i in range(n)]
               for a in range(P) for b in range(Q)]
    for i in A:
        for j in B:
            lits=[e(j,i),e(succ[j],pred[i])]
            while monotonic()-clocks<seconds:
                s.conf_budget(18000)
                res=s.solve_limited(assumptions=lits)
                if res is None:
                    unknown+=1;break
                if not res:
                    unsat+=1
                    add([-lits[0],-lits[1]])
                    break
                C=find_cycle(set(s.get_model()))
                if not C:
                    stuck+=1;break
                for r in rotations: add([-e(r[x],r[y]) for x,y in C])
                blocked+=1
            if monotonic()-clocks>=seconds or stuck: break
        if monotonic()-clocks>=seconds or stuck: break
    print((P,Q),"opposite positions UNSAT/unknown/stuck of total",
          (unsat,unknown,stuck),P*Q,"Hamilton blocker orbits",blocked,
          "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-clocks,2),flush=True)
    s.delete();h.delete()
for P,Q in ((3,3),(3,12),(6,9),(3,27),(10,10),(10,30),(20,20),(3,37)):
    probe(P,Q)
```
