```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver

def experiment(n, seconds):
    start = monotonic()
    K = 4
    cells = [(r,k) for r in range(n) for k in range(r+1)]
    free = [(r,k) for r in range(1,n-1) for k in range(r)]
    d, nx, nc = len(free), len(cells), n*(n-1)
    nh = nx+2*nc
    N = nh+n-1
    xi = {p:i for i,p in enumerate(cells)}
    tri = np.tril_indices(n)
    def x(r,k): return xi.get((r,k),-1)
    def c(r,k): return nh+r-1 if k == -1 else nx+(r-1)*n+k
    def b(r,k): return -1 if r<0 else nx+nc+r*(n-1)+k
    def slack(X,gap):
        P,Q = X.cumsum(1),X.cumsum(0)
        C = gap[:,None]+np.pad(P[:-1,:-1],((0,0),(1,0)))-P[1:]
        B = np.pad(Q[:-1,:-1],((1,0),(0,0)))-Q[:,1:]
        return np.concatenate((X[tri],C.ravel(),B.ravel(),gap))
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
    names,pats = [],[]
    for r,s in combinations(range(n),2):
        for i,j in combinations(range(r+1),2):
            names.append((r+1,s+1,i+1,j+1))
            pats.append([int(r<=a<s and i<=k<j) for a,k in free])
    pats = np.array(pats,dtype=int)
    moves = pats@D.T
    keys = {tuple(sign*u):j for j,u in enumerate(pats) for sign in (-1,1)}
    def ge(i,t): return 1 if t==0 else (-1 if i<0 else 2+K*int(i)+int(t)-1)
    def sel(j): return 2+K*N+j
    hp = [sel(len(pats))+i for i in range(d)]
    ctl = hp[-1]+1
    def req(w): return [ge(i,w[i]) for i in np.flatnonzero(w>0)]
    with Solver(name='g4') as outer, Solver(name='g4') as inner:
        def clause(lits):
            z = set(map(int,lits))
            if 1 in z or any(-p in z for p in z): return
            z.discard(-1)
            outer.add_clause(list(z))
        def ic(lits):
            inner.add_clause(list(map(int,lits)))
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
        clause([sel(j) for j in range(len(pats))])
        for i,j in combinations(range(len(pats)),2): clause([-sel(i),-sel(j)])

        def forbid(h):
            w = D@h
            assert np.any(h) and np.max(-w)<=K
            j = keys.get(tuple(h))
            clause(([] if j is None else [sel(j)])+[-p for p in req(-w)])
        for j,(u,w) in enumerate(zip(pats,moves)):
            for p in req(abs(w)): clause([-sel(j),p])
            forbid(u); forbid(-u)
            clause([-ctl,-sel(j),-hp[np.flatnonzero(u)[0]]])
        seen = set()
        for i,j in combinations(range(len(pats)),2):
            for u in (pats[i]+pats[j],pats[i]-pats[j]):
                for h in (u,-u):
                    key = h.astype(np.int8).tobytes()
                    if key not in seen:
                        seen.add(key)
                        forbid(h)
        clause([-ctl]+hp)
        for i,row in enumerate(D):
            v = [hp[k] for k in np.flatnonzero(row%2)]
            for bits in product((0,1),repeat=len(v)):
                if sum(bits)%2:
                    clause([ge(i,1)]+[-p if s else p for p,s in zip(v,bits)])
        assert outer.solve(assumptions=[-ctl,sel(0)])

        def h0(k): return 1+2*int(k)
        def h1(k): return 2+2*int(k)
        def relax(i,t): return 2*d+1+K*int(i)+int(t)-1
        def mark(j): return 2*d+1+K*N+j
        def mismatch(k,y):
            return [h0(k)] if y==-1 else ([-h1(k)] if y==1 else [-h0(k),h1(k)])
        def notpoint(h):
            return [p for k,y in enumerate(h) for p in mismatch(k,y)]
        for k in range(d): ic([-h1(k),h0(k)])
        ic(notpoint(np.zeros(d,dtype=int)))
        for j,u in enumerate(pats):
            for h in (u,-u): ic([-mark(j)]+notpoint(h))
        for i,row in enumerate(D):
            js = list(map(int,np.flatnonzero(row)))
            vals = [int(row[k]) for k in js]
            assert sum(map(abs,vals))<=K
            for t in range(2,K+1):
                ic([-relax(i,t),relax(i,t-1)])
            for ys in product((-1,0,1),repeat=len(js)):
                t = -sum(a*y for a,y in zip(vals,ys))
                if t>0:
                    ic([relax(i,t)]+[p for k,y in zip(js,ys) for p in mismatch(k,y)])

        def minor(s):
            basis,inds = {},[]
            for i in np.flatnonzero(s==0):
                v = D[i].copy()%101
                for p,w in sorted(basis.items()):
                    if v[p]: v = (v-v[p]*w)%101
                nz = np.flatnonzero(v)
                if len(nz):
                    p = int(nz[0])
                    basis[p] = v*pow(int(v[p]),-1,101)%101
                    inds.append(int(i))
                    if len(inds)==d-1: return inds
            return []

        def farkas(s):
            fin = np.flatnonzero(s<K)
            G = np.vstack((F,-F[fin]))
            rhs = np.r_[s,-s[fin]]
            lp = linprog(np.ones(len(rhs)),A_eq=np.vstack((G.T,rhs)),
                         b_eq=np.r_[np.zeros(F.shape[1]),1.],bounds=(0,None),method="highs")
            if not lp.success: return None
            fr = [Fraction(float(t)).limit_denominator(100000) if t>1e-9 else Fraction(0)
                  for t in lp.x]
            den = lcm(*(v.denominator for v in fr))
            y = np.array([int(v*den) for v in fr],dtype=object)
            if min(y)<0 or any(y@G) or y@rhs<=0: return None
            cut = [-ge(i,s[i]) for i in range(N) if y[i] and s[i]>0]
            cut += [ge(i,s[i]+1) for a,i in enumerate(fin) if y[N+a]]
            return cut

        stats = Counter()
        examples = []
        attempted = 0
        for j in range(len(pats)):
            if monotonic()-start>seconds: break
            attempted += 1
            while monotonic()-start<=seconds:
                outer.conf_budget(30000)
                res = outer.solve_limited(assumptions=[ctl,sel(j)])
                if res is not True:
                    stats["excluded marks" if res is False else "outer cutoff"]+=1
                    break
                pos = set(outer.get_model())
                s = np.array([sum(ge(i,t) in pos for t in range(1,K+1)) for i in range(N)])
                limit = [-relax(i,v+1) for i,v in enumerate(s) if v<K]
                if inner.solve(assumptions=[mark(j)]+limit):
                    pt = set(inner.get_model())
                    h = np.array([int(h0(k) in pt)+int(h1(k) in pt)-1 for k in range(d)])
                    assert np.all(s+D@h>=0) and np.any(h) and not any(
                        np.array_equal(h,sg*pats[j]) for sg in (-1,1))
                    forbid(h); forbid(-h)
                    stats["fourth-array cuts"]+=1
                    continue
                rows = minor(s)
                if rows:
                    clause([ge(i,1) for i in rows])
                    stats["minor cuts"]+=1
                    continue
                cut = farkas(s)
                if cut is not None:
                    clause(cut)
                    stats["exact Farkas cuts"]+=1
                    continue
                stats["surviving marks"]+=1
                if len(examples)<3:
                    ub = np.where(s<K,s,np.inf)
                    z = milp(np.ones(F.shape[1]),integrality=np.ones(F.shape[1]),
                             constraints=LinearConstraint(F,s,ub),
                             bounds=Bounds(0,np.inf),options={"time_limit":1.5})
                    example = [names[j],''.join(map(str,s))]
                    if z.x is not None:
                        a = np.rint(z.x).astype(int)
                        if np.all(F@a>=s) and np.all(F@a<=ub):
                            X = np.zeros((n,n),dtype=int)
                            X[tri] = a[:nx]
                            lam = np.r_[a[nx:][::-1].cumsum()[::-1],0]
                            example += [tuple(map(int,lam)),tuple(map(int,X.sum(0))),
                                        tuple(map(int,lam+X.sum(1))),list(map(int,a[:nx]))]
                    examples.append(example)
                break
        print("rank",n,"marks",len(pats),"attempted",attempted,"stats",dict(stats),
              "survivors (require full LR counts)",examples,
              "seconds",round(monotonic()-start,1),flush=True)

for n,seconds in [(5,10),(6,40),(7,85),(8,120)]:
    experiment(n,seconds)
```
