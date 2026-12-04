```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver

# Remove the restriction on the marked step U. The rectangular marks were
# excluded separately in turn 5. For every remaining mark, even one legal
# signed rectangle at A would be a fourth tableau.
def run(n, budget):
    start = monotonic()
    K = 4
    cells = [(r,k) for r in range(n) for k in range(r+1)]
    free = [(r,k) for r in range(1,n-1) for k in range(r)]
    nx, nc, d = len(cells), n*(n-1), len(free)
    nh = nx+2*nc
    N = nh+n-1
    tri = np.tril_indices(n)
    xi = {p:i for i,p in enumerate(cells)}
    def x(r,k): return xi.get((r,k),-1)
    def c(r,k): return nh+r-1 if k==-1 else nx+(r-1)*n+k
    def b(r,k): return -1 if r<0 else nx+nc+r*(n-1)+k
    def slack(X,gap):
        P,Q = X.cumsum(1), X.cumsum(0)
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
    assert abs(D).sum(1).max()<=K
    def ge(i,t): return 1 if t==0 else (-1 if i<0 else 2+K*int(i)+int(t)-1)
    def req(w): return [ge(i,w[i]) for i in np.flatnonzero(w>0)]
    P = [2+K*N+k for k in range(d)]
    Q = [P[-1]+1+k for k in range(d)]
    R = [Q[-1]+1+k for k in range(d)]
    top = R[-1]
    stats = Counter()
    with Solver(name='g4') as outer, Solver(name='g4') as inner:
        def clause(lits):
            z = set(map(int,lits))
            if 1 in z or any(-p in z for p in z): return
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

        # In a three-point collinear fiber U is primitive. Its parity P is
        # nonzero. If the reversible space has dimension >=2, its saturated
        # integer kernel has another independent element modulo 2. Thus P,Q,
        # and P xor Q are all nonzero. No bound on either direction is used.
        clause(P); clause(Q); clause(R)
        for a,b_,c_ in zip(P,Q,R):
            for e in product((0,1),repeat=3):
                if sum(e)%2: clause([-v if k else v for v,k in zip((a,b_,c_),e)])
        for i,row in enumerate(D):
            js = list(np.flatnonzero(row%2))
            for bits in product((0,1),repeat=len(js)):
                if sum(bits)%2:
                    for L in (P,Q):
                        clause([ge(i,1)]+[-L[k] if bit else L[k] for k,bit in zip(js,bits)])

        for r,s in combinations(range(n),2):
            for i,j in combinations(range(r+1),2):
                h = np.array([int(r<=a<s and i<=k<j) for a,k in free])
                w = D@h
                for v in (w,-w): clause([-t for t in req(-v)])

        # Inner solver finds any integral fourth-array candidate in the
        # ternary hive-coordinate box. Lack of a witness here is NOT a cut.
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
            # If A+h is legal then h MUST be +/-U. Hence A-h must also be
            # legal, P=h mod 2, and no other registered line may be selected.
            nonlocal top,last
            if h[np.flatnonzero(h)[0]]<0: h=-h
            key = tuple(h)
            assert key not in registry
            flag,acc = top+1,top+2
            top += 2
            if last is not None:
                clause([-last,acc]); clause([-last,-flag])
            clause([-flag,acc])
            last = acc
            w = D@h
            for v in (w,-w): clause([flag]+[-t for t in req(-v)])
            for t in req(abs(w)): clause([-flag,t])
            for i,a in enumerate(h): clause([-flag,P[i] if a%2 else -P[i]])
            clause([-flag,-Q[np.flatnonzero(h)[0]]])
            gate = 2*d+1+K*N+len(registry)
            for v in (h,-h): ic([-gate]+notpoint(v))
            registry[key] = (flag,gate)

        def rankcut(s):
            basis,indices = {},[]
            for i in np.flatnonzero(s==0):
                v = D[i].copy()%101
                for p,w in sorted(basis.items()):
                    if v[p]: v=(v-v[p]*w)%101
                ix = np.flatnonzero(v)
                if len(ix):
                    p=int(ix[0])
                    basis[p]=v*pow(int(v[p]),-1,101)%101
                    indices.append(int(i))
                    if len(indices)==d-1: return [ge(i,1) for i in indices]
            return None

        def farkas(s):
            fin=np.flatnonzero(s<K)
            G=np.vstack((F,-F[fin]))
            rhs=np.r_[s,-s[fin]]
            lp=linprog(np.ones(len(rhs)), A_eq=np.vstack((G.T,rhs)),
                       b_eq=np.r_[np.zeros(F.shape[1]),1.],bounds=(0,None),method="highs")
            if not lp.success: return None
            fr=[Fraction(float(v)).limit_denominator(100000) if v>1e-9 else Fraction(0)
                for v in lp.x]
            den=lcm(*(q.denominator for q in fr))
            y=np.array([int(q*den) for q in fr],dtype=object)
            if min(y)<0 or any(y@G) or y@rhs<=0: return None
            return ([-ge(i,s[i]) for i in range(N) if y[i] and s[i]]+
                    [ge(i,s[i]+1) for j,i in enumerate(fin) if y[N+j]])

        # Split by the first nonzero parity bit of the unknown marked step.
        excluded=[]
        survivors=[]
        for pivot in range(d):
            assumptions = [-v for v in P[:pivot]]+[P[pivot],-Q[pivot]]
            while monotonic()-start<budget:
                outer.conf_budget(18000)
                result=outer.solve_limited(assumptions=assumptions)
                if result is False:
                    excluded.append(pivot)
                    break
                if result is None:
                    stats["conflict cutoff"]+=1
                    break
                pos=set(outer.get_model())
                s=np.array([sum(ge(i,t) in pos for t in range(1,K+1)) for i in range(N)])
                picked=[(h,g) for h,(f,g) in registry.items() if f in pos]
                assert len(picked)<=1
                lim=[-relax(i,v+1) for i,v in enumerate(s) if v<K]
                if inner.solve(assumptions=lim+[g for h,g in picked]):
                    pt=set(inner.get_model())
                    h=np.array([int(h0(k) in pt)+int(h1(k) in pt)-1 for k in range(d)])
                    assert np.any(h) and np.all(s+D@h>=0)
                    register(h)
                    stats["learned primitive lines"]+=1
                    continue
                cut=rankcut(s)
                if cut is not None:
                    clause(cut); stats["exact minor cuts"]+=1
                    continue
                cut=farkas(s)
                if cut is not None:
                    clause(cut); stats["exact Farkas cuts"]+=1
                    continue
                stats["surviving pivots"]+=1
                if len(survivors)<3:
                    ub=np.where(s<K,s,np.inf)
                    z=milp(np.ones(F.shape[1]),integrality=np.ones(F.shape[1]),
                           constraints=LinearConstraint(F,s,ub),bounds=Bounds(0,np.inf),
                           options={"time_limit":2.})
                    info=[pivot,''.join(map(str,s)),[list(map(int,h)) for h,g in picked]]
                    if z.x is not None:
                        a=np.rint(z.x).astype(int)
                        if np.all(F@a>=s) and np.all(F@a<=ub):
                            X=np.zeros((n,n),dtype=int)
                            X[tri]=a[:nx]
                            lam=np.r_[a[nx:][::-1].cumsum()[::-1],0]
                            info.extend([tuple(map(int,lam)),tuple(map(int,X.sum(0))),
                                         tuple(map(int,lam+X.sum(1))),list(map(int,a[:nx]))])
                    survivors.append(info)
                break
            if monotonic()-start>=budget: break
        print("rank",n,"nonrectangle pivot classes",d,"UNSAT pivots",excluded,
              dict(stats),"sample survivors (not LR certificates)",survivors,
              "seconds",round(monotonic()-start,1),flush=True)

for n,budget in [(5,10),(6,35),(7,85),(8,125)]:
    run(n,budget)
```
