```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver

# Does the midpoint have even a ONE-SIDED tangent direction off its marked
# line? Normalize this direction to zero at a nonzero coordinate of U by
# subtracting a real multiple of U. This is valid because both signs of U
# annihilate every zero slack at the midpoint.
def run(n, budget):
    start = monotonic()
    K = 4
    cells = [(r,k) for r in range(n) for k in range(r+1)]
    free = [(r,k) for r in range(1,n-1) for k in range(r)]
    nx, nc, d = len(cells), n*(n-1), len(free)
    N = nx+2*nc+n-1
    tri = np.tril_indices(n)
    xi = dict(zip(cells,range(nx)))
    def x(r,k): return xi.get((r,k),-1)
    def c(r,k): return nx+2*nc+r-1 if k==-1 else nx+(r-1)*n+k
    def b(r,k): return -1 if r<0 else nx+nc+r*(n-1)+k
    def slack(X,gap):
        P,Q = X.cumsum(1),X.cumsum(0)
        C = gap[:,None]+np.pad(P[:-1,:-1],((0,0),(1,0)))-P[1:]
        B = np.pad(Q[:-1,:-1],((1,0),(0,0)))-Q[:,1:]
        return np.r_[X[tri],C.ravel(),B.ravel(),gap]
    F = []
    for z in np.eye(nx+n-1,dtype=int):
        X = np.zeros((n,n),dtype=int)
        X[tri] = z[:nx]
        F.append(slack(X,z[nx:]))
    F = np.array(F).T.copy()
    D = []
    for r,k in free:
        H = np.zeros((n+1,n+1),dtype=int)
        H[r+1,k+1] = 1
        D.append(slack(np.diff(np.diff(H,axis=0),axis=1),np.zeros(n-1,dtype=int)))
    D = np.array(D).T.copy()
    def ge(i,t): return 1 if t==0 else (-1 if i<0 else 2+K*int(i)+int(t)-1)
    def req(w): return [ge(i,w[i]) for i in np.flatnonzero(w>0)]
    P = [2+K*N+k for k in range(d)]
    def le(i,j): return 1 if i==j else P[-1]+1+int(i)*(d+1)+int(j)
    top = P[-1]+(d+1)**2+1
    stats = Counter()
    with Solver(name='g4') as outer, Solver(name='g4') as inner:
        def clause(lits):
            z = set(map(int,lits))
            if 1 in z or any(-v in z for v in z): return
            z.discard(-1)
            outer.add_clause(list(z))
        def ic(lits): inner.add_clause(list(map(int,lits)))
        outer.add_clause([1])
        for i in range(N):
            for t in range(2,K+1): clause([-ge(i,t),ge(i,t-1)])
        for r in range(n):
            for k in range(r,n-1): clause([-ge(b(r,k),1)])
        def equal(a,b_,c_,d_):
            for aa,bb,cc,dd in ((a,b_,c_,d_),(c_,d_,a,b_)):
                for t in range(1,K+1):
                    for h in range(t+1):
                        for j in range(1,t+1):
                            clause([-ge(aa,h),-ge(bb,t-h),ge(cc,j),ge(dd,t+1-j)])
        for r in range(1,n):
            for k in range(n):
                equal(c(r,k),x(r,k),c(r,k-1),x(r-1,k-1))
                if k:
                    equal(b(r,k-1),x(r,k),b(r-1,k-1),x(r-1,k-1))
                    equal(c(r,k),b(r-1,k-1),c(r,k-1),b(r,k-1))
        clause(P)
        for i,j in combinations(range(d+1),2): clause([le(i,j),le(j,i)])
        for i,j,k in permutations(range(d+1),3):
            clause([-le(i,j),-le(j,k),le(i,k)])
        # Index d is the constant zero. le is the weak order of the real
        # normalized tangent coordinates, not a bound on their magnitudes.
        clause([-v for k in range(d) for v in (le(k,d),le(d,k))])
        for i,row in enumerate(D):
            js = list(np.flatnonzero(row%2))
            for bits in product((0,1),repeat=len(js)):
                if sum(bits)%2:
                    clause([ge(i,1)]+[-P[k] if bit else P[k] for k,bit in zip(js,bits)])
            pos = [k for k,a in enumerate(row) for _ in range(max(0,a))]
            neg = [k for k,a in enumerate(row) for _ in range(max(0,-a))]
            assert len(pos)<=2 and len(neg)<=2
            a,b_ = pos+[d]*(2-len(pos))
            u,v = neg+[d]*(2-len(neg))
            for u1,v1 in ((u,v),(v,u)):
                pre = [ge(i,1),-le(a,u1),-le(b_,v1)]
                clause(pre+[le(u1,a)]); clause(pre+[le(v1,b_)])

        def h0(k): return 1+2*int(k)
        def h1(k): return 2+2*int(k)
        def relax(i,t): return 2*d+1+K*int(i)+int(t)-1
        def mismatch(k,y):
            return [h0(k)] if y==-1 else ([-h1(k)] if y==1 else [-h0(k),h1(k)])
        def notpoint(h):
            return [p for k,y in enumerate(h) for p in mismatch(k,y)]
        for k in range(d): ic([-h1(k),h0(k)])
        ic(notpoint(np.zeros(d,dtype=int)))
        for i,row in enumerate(D):
            js = list(map(int,np.flatnonzero(row)))
            for t in range(2,K+1): ic([-relax(i,t),relax(i,t-1)])
            for ys in product((-1,0,1),repeat=len(js)):
                t = -sum(int(row[k])*y for k,y in zip(js,ys))
                if t>0: ic([relax(i,t)]+[p for k,y in zip(js,ys) for p in mismatch(k,y)])

        registry = {}
        last = None
        def register(h):
            nonlocal top,last
            if h[np.flatnonzero(h)[0]]<0: h=-h
            key = tuple(h)
            assert key not in registry
            flag,acc = top+1,top+2
            top += 2
            if last is not None:
                clause([-last,acc]); clause([-last,-flag])
            clause([-flag,acc]); last=acc
            w = D@h
            assert np.max(abs(w))<=K
            for v in (w,-w): clause([flag]+[-p for p in req(-v)])
            for p in req(abs(w)): clause([-flag,p])
            for i,a in enumerate(h): clause([-flag,P[i] if a%2 else -P[i]])
            gate = 2*d+1+K*N+len(registry)
            for v in (h,-h): ic([-gate]+notpoint(v))
            registry[key]=(flag,gate)
        for r,s_ in combinations(range(n),2):
            for i,j in combinations(range(r+1),2):
                register(np.array([int(r<=a<s_ and i<=k<j) for a,k in free]))

        def dual(G,target):
            # Return only an integer-verified nonnegative linear combination.
            lp=linprog(np.ones(len(G)),A_eq=G.T,b_eq=target,bounds=(0,None),method="highs")
            if not lp.success: return None
            fr=[Fraction(float(v)).limit_denominator(100000) if v>1e-9 else Fraction(0)
                for v in lp.x]
            den=lcm(*(q.denominator for q in fr))
            y=np.array([int(q*den) for q in fr],dtype=object)
            return y if min(y)>=0 and np.all(y@G==den*target.astype(object)) else None

        def actual_counts(a):
            X=np.zeros((n,n),dtype=int); X[tri]=a[:nx]
            lam=tuple(map(int,np.r_[a[nx:][::-1].cumsum()[::-1],0]))
            mu=tuple(map(int,X.sum(0)))
            nu=tuple(map(int,np.array(lam)+X.sum(1)))
            def count(M,cap):
                target=[M*y for y in mu]
                used=[0]*n
                rows=[[0]*n for _ in range(n)]
                ans=0
                def visit(r):
                    nonlocal ans
                    if r==n:
                        assert used==target
                        ans+=1
                        return
                    width=M*(nu[r]-lam[r])
                    gap=M*(lam[r-1]-lam[r]) if r else width
                    prev=rows[r-1] if r else [0]*n
                    def fill(k,left,column_cap):
                        if ans>=cap: return
                        if k>r:
                            if left==0:
                                for j in range(r+1): used[j]+=rows[r][j]
                                visit(r+1)
                                for j in range(r+1): used[j]-=rows[r][j]
                            return
                        hi=min(left,target[k]-used[k],column_cap)
                        if k: hi=min(hi,used[k-1]-used[k])
                        lo=left if k==r else 0
                        for z in range(lo,hi+1):
                            rows[r][k]=z
                            fill(k+1,left-z,column_cap-z+prev[k])
                            if ans>=cap: break
                    fill(0,width,gap)
                visit(0)
                return ans
            base=count(1,4)
            seq=[base]
            if base==3:
                for M in range(2,min(d,5)+1):
                    mx=(M+1)*(M+2)//2
                    seq.append(count(M,mx+1))
                    if seq[-1]>mx: break
            return (lam,mu,nu,seq)

        excluded=[]; survivors=[]
        for pivot in range(d):
            assumptions = [-v for v in P[:pivot]]+[P[pivot],le(pivot,d),le(d,pivot)]
            while monotonic()-start<budget:
                outer.conf_budget(18000)
                result=outer.solve_limited(assumptions=assumptions)
                if result is False:
                    excluded.append(pivot)
                    break
                if result is None:
                    stats["conflict cutoff"]+=1
                    break
                model=set(outer.get_model())
                s=np.array([sum(ge(i,t) in model for t in range(1,K+1)) for i in range(N)])
                picked=[(h,g) for h,(f,g) in registry.items() if f in model]
                assert len(picked)<=1
                lim=[-relax(i,v+1) for i,v in enumerate(s) if v<K]
                if inner.solve(assumptions=lim+[g for h,g in picked]):
                    pt=set(inner.get_model())
                    h=np.array([int(h0(k) in pt)+int(h1(k) in pt)-1 for k in range(d)])
                    assert np.any(h) and np.all(s+D@h>=0)
                    register(h); stats["new marked lines"]+=1
                    continue
                iz=np.flatnonzero(s==0)
                keep=[k for k in range(d) if k!=pivot]
                G=D[iz][:,keep]
                cut=False
                for j,k in enumerate(keep):
                    sign=1 if le(k,d) not in model else (-1 if le(d,k) not in model else 0)
                    if not sign: continue
                    target=np.zeros(d-1,dtype=int); target[j]=-sign
                    y=dual(G,target)
                    if y is not None:
                        # If the supporting slacks vanish, Dh>=0 gives
                        # -sign*h[k]>=0 whenever h[pivot]=0.
                        clause([-le(pivot,d),-le(d,pivot),le(k,d) if sign==1 else le(d,k)]
                               +[ge(i,1) for i,t in zip(iz,y) if t])
                        stats["exact tangent cuts"]+=1; cut=True
                if cut: continue
                fin=np.flatnonzero(s<K)
                J=np.vstack((F,-F[fin]))
                rhs=np.r_[s,-s[fin]]
                target=np.r_[np.zeros(F.shape[1],dtype=int),1]
                y=dual(np.column_stack((J,rhs)),target)
                if y is not None:
                    clause([-ge(i,s[i]) for i in range(N) if y[i] and s[i]]+
                           [ge(i,s[i]+1) for a,i in enumerate(fin) if y[N+a]])
                    stats["exact midpoint cuts"]+=1
                    continue
                stats["surviving pivots"]+=1
                if len(survivors)<3:
                    ub=np.where(s<K,s,np.inf)
                    z=milp(np.ones(F.shape[1]),integrality=np.ones(F.shape[1]),
                           constraints=LinearConstraint(F,s,ub),bounds=Bounds(0,np.inf),
                           options={"time_limit":1.5})
                    example=[pivot, [tuple(map(int,h)) for h,g in picked]]
                    if z.x is not None:
                        a=np.rint(z.x).astype(int)
                        if np.all(F@a>=s) and np.all(F@a<=ub):
                            example.extend([actual_counts(a),tuple(map(int,a[:nx]))])
                    survivors.append(example)
                break
            if monotonic()-start>=budget: break
        print("rank",n,"total pivots",d,"UNSAT for off-line one-sided tangent",excluded,
              dict(stats),"examples (H1 capped at 4, HM at binom(M+2,2)+1)",survivors,
              "seconds",round(monotonic()-start,1),flush=True)

for n,budget in [(5,10),(6,35),(7,85),(8,125)]:
    run(n,budget)
```
