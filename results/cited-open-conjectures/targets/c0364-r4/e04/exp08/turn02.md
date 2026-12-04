```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def run(n):
    K = 4
    cells = list(zip(*np.tril_indices(n)))
    nx = len(cells)
    nc = n*(n-1)
    nh = nx+2*nc
    N = nh+n-1
    xi = {p:i for i,p in enumerate(cells)}
    def x(r,k): return xi.get((r,k), -1)
    def c(r,k): return nh+r-1 if k == -1 else nx+(r-1)*n+k
    def b(r,k): return -1 if r < 0 else nx+nc+r*(n-1)+k
    def ge(i,t):
        return 1 if t == 0 else (-1 if i < 0 else 2+K*i+t-1)
    def sel(j): return 2+K*N+j
    def mask(v): return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

    names, moves = [], []
    for r,s in combinations(range(n),2):
        for i,j in combinations(range(r+1),2):
            X = np.zeros((n,n),dtype=np.int8)
            X[r,i]=X[s,j]=1
            X[r,j]=X[s,i]=-1
            P=X.cumsum(axis=1)
            Q=X.cumsum(axis=0)
            C=np.pad(P[:-1,:-1],((0,0),(1,0)))-P[1:]
            B=np.pad(Q[:-1,:-1],((1,0),(0,0)))-Q[:,1:]
            moves.append(np.concatenate((X[np.tril_indices(n)],C.ravel(),B.ravel())).astype(np.int8))
            names.append((r+1,s+1,i+1,j+1))
    rectkeys = {w.tobytes() for u in moves for w in (u,-u)}
    signed = [(mask(w<0),mask(w< -1),j) for j,u in enumerate(moves) for w in (u,-u)]
    def forced(L):
        m1,m2=~mask(L>=1),~mask(L>=2)
        out=set()
        for a,b_,j in signed:
            if not (a&m1 or b_&m2):
                out.add(j)
                if len(out)==2: break
        return out
    def req(L):
        return [ge(int(i),int(L[i])) for i in np.flatnonzero(L>0)]

    with Solver(name='g4') as sat:
        def clause(lits):
            z=set(lits)
            if 1 in z or any(-p in z for p in z): return
            z.discard(-1)
            sat.add_clause(list(z))
        sat.add_clause([1])
        for i in range(N):
            for t in range(2,K+1):
                clause([-ge(i,t),ge(i,t-1)])
        for r in range(n):
            for k in range(r,n-1): clause([-ge(b(r,k),1)])

        # Necessary exact integer conditions in the threshold abstraction:
        # a+b=c+d implies min(K,a+b)=min(K,c+d).
        def equal_sums(a,b_,c_,d):
            for a,b_,c_,d in ((a,b_,c_,d),(c_,d,a,b_)):
                for t in range(1,K+1):
                    for h in range(t+1):
                        for j in range(1,t+1):
                            clause([-ge(a,h),-ge(b_,t-h),ge(c_,j),ge(d,t+1-j)])
        for r in range(1,n):
            for k in range(n):
                equal_sums(c(r,k),x(r,k),c(r,k-1),x(r-1,k-1))
                if k:
                    equal_sums(b(r,k-1),x(r,k),b(r-1,k-1),x(r-1,k-1))
                    equal_sums(c(r,k),b(r-1,k-1),c(r,k-1),b(r,k-1))

        # In a base-three marked fiber the two signs of U are legal,
        # and no signed rectangle other than these can be legal.
        clause([sel(j) for j in range(len(moves))])
        for i,j in combinations(range(len(moves)),2):
            clause([-sel(i),-sel(j)])
        for j,u in enumerate(moves):
            for p in req(np.abs(u)): clause([-sel(j),p])
            for w in (u,-u):
                clause([sel(j)]+[-p for p in req(-w)])

        unresolved=[]
        total=0
        for i,j in combinations(range(len(moves)),2):
            for sign in (1,-1):
                total+=1
                v=moves[i]+sign*moves[j]
                assert np.abs(v).max()<=K
                # Forbid every other nonzero base displacement which is
                # the signed sum of two distinct rectangles, not just V.
                if v.tobytes() not in rectkeys:
                    for w in (v,-v): clause([-p for p in req(-w)])
                if v.min()>=-1 or v.max()<=1: continue
                L=(np.abs(v)+1)//2
                f=forced(L)
                if len(f)>=2: continue
                if f:
                    u=moves[next(iter(f))]
                    L1=np.maximum(L,np.abs(u))
                    if np.all(v>=-L1) or np.all(-v>=-L1) or len(forced(L1))>=2:
                        continue
                unresolved.append((i,j,sign,req(L)))
        assert sat.solve(assumptions=[sel(0)]), "marked segment control rejected"
        hist=Counter()
        examples=[]
        for i,j,sign,assume in unresolved:
            if not sat.solve(assumptions=assume):
                hist["excluded by integer threshold SAT"]+=1
            else:
                hist["abstractly feasible"]+=1
                if len(examples)<4:
                    pos=set(sat.get_model())
                    u=next(h for h in range(len(moves)) if sel(h) in pos)
                    examples.append((names[i],sign,names[j],"marked",names[u]))
        print("rank",n,"presentations",total,"after original screen",len(unresolved),
              dict(hist),"survivors (not certificates)",examples,flush=True)

for n in (6,7,8):
    run(n)
```
