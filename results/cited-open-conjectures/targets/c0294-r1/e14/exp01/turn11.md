```python
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def test(P,Q,k,budget=16):
    A=list(range(P)); B=list(range(P,P+Q)); n=P+Q
    nxt=A[1:]+A[:1]+B[1:]+B[:1]
    prv=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    s=Solver(name="cadical195")
    add=s.add_clause
    def arc(x,y): return 1+x*n+y
    v=n*n
    def new():
        nonlocal v
        v+=1
        return v
    def atmost(xs,b):
        nonlocal v
        if len(xs)<=b: return
        c=CardEnc.atmost(xs,b,top_id=v,encoding=EncType.seqcounter)
        v=max(v,c.nv)
        for cl in c: add(cl)
    miss=[[0]*n for _ in range(n)]
    for x,y in combinations(range(n),2):
        a,b,z=arc(x,y),arc(y,x),new()
        miss[x][y]=miss[y][x]=z
        add([a,b,z]);add([-a,-b]);add([-a,-z]);add([-b,-z])
    for x,y,z in combinations(range(n),3):
        a,b,c=miss[x][y],miss[y][z],miss[z][x]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for x in range(n):
        atmost([z for z in miss[x] if z],k-1)
        add([arc(x,nxt[x])])
    # Lex minimum implies more than just forbidding improved factors:
    # neither original cycle can have length less than itself, so ANY
    # alternate Hamilton traversal on a single side can stand in for it.
    # Record possible successor arcs of such traversals, with no change
    # required on the opposite side.
    def side(X):
        N=len(X)
        H={(i,j):new() for i in X for j in X if i!=j}
        F={(i,j):new() for i in X for j in X if i!=j}
        for i in X:
            add([H[i,nxt[i]]]); add([F[nxt[i],i]])
        for m in (2,3,4):
            pats=[p for p in permutations(range(m))
                  if all(b!=(a+1)%m for a,b in zip(p,p[1:]))]
            for cuts in combinations(X,m):
                starts=tuple(nxt[i] for i in cuts)
                ends=cuts[1:]+cuts[:1]
                for p in pats:
                    links=[(ends[a],starts[b]) for a,b in zip(p,p[1:])]
                    if any(i==j or nxt[j]==i for i,j in links): continue
                    u,w=starts[p[0]],ends[p[-1]]
                    if u!=w: add([-arc(i,j) for i,j in links]+[F[u,w]])
        for (u,w),f in F.items():
            add([-f,-arc(w,u),H[w,u]])
        return H,F
    HA,FA=side(A); HB,FB=side(B)
    # A bad arc x->y requires another arc succ(x)->pred(y).
    # If two such arcs on opposite sides have alternate Hamilton successors
    # enabling even one two-cut merge, minimality is contradicted.
    def bridge(X,Y,H):
        Z={}
        for i in X:
            for j in Y:
                z=Z[i,j]=new()
                for h in X:
                    if h!=i: add([-H[i,h],-arc(j,h),z])
        return Z
    ZA=bridge(A,B,HA); ZB=bridge(B,A,HB)
    for i in A:
        for j in B:
            add([-ZA[i,j],-ZB[j,i]])
    # Also allow cuts that do not individually close each alternate
    # spanning path into a cycle.
    def pathbridge(X,Y,F):
        D={}
        for i in X:
            for j in Y:
                z=D[i,j]=new()
                for h in X:
                    if h!=i: add([-F[i,h],-arc(h,j),z])
        return D
    DA=pathbridge(A,B,FA); DB=pathbridge(B,A,FB)
    for i in A:
        for j in B: add([-DA[i,j],-DB[j,i]])
    # Three cuts that detach a short cycle. Permit an arbitrary previously
    # certified Hamilton path on the side that gets joined to the remainder.
    for X,Y,D in ((A,B,DB),(B,A,DA)):
        for t,first in enumerate(X):
            for m in range(3,min(P,Q)):
                last=X[(t+m-1)%len(X)]
                for j in Y:
                    add([-arc(last,first),-arc(prv[first],j),-D[j,nxt[last]]])
    # Four alternating cuts, using the original cycle successors.
    for i,h in combinations(A,2):
        f,r=new(),new()
        add([-f,-r])
        for j in B:
            add([-arc(i,nxt[j]),-arc(j,nxt[h]),f])
            add([-arc(h,nxt[j]),-arc(j,nxt[i]),r])
    add([arc(A[0],B[0])]); add([arc(A[1],B[-1])])
    start=monotonic(); yes=no=unknown=0
    for i in A:
        for j in B:
            lits=[arc(j,i),arc(nxt[j],prv[i])]
            s.conf_budget(6000)
            res=s.solve_limited(assumptions=lits)
            if res:
                yes+=1
                break
            if res is None:
                unknown+=1
            else:
                no+=1; add([-u for u in lits])
            if monotonic()-start>budget: break
        if yes or monotonic()-start>budget: break
    print((P,Q,k),"root pairs: UNSAT/SAT residual/unknown/not tried",
          (no,yes,unknown,P*Q-no-yes-unknown),
          "solve seconds",round(monotonic()-start,2),flush=True)
    s.delete()

for p,q,k in ((3,3,6),(3,12,6),(3,27,6),(5,25,6),(10,20,6),(15,15,6),
              (3,32,7),(3,37,8),(10,30,8),(20,20,8)):
    test(p,q,k)
```
