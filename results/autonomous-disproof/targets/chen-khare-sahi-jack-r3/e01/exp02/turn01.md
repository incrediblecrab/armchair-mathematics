```python
from fractions import Fraction as Q
from functools import cache, reduce
from itertools import permutations, combinations
from math import gcd, lcm, prod
from collections import Counter
import sympy as S
import numpy as np
from scipy.optimize import linprog

@cache
def parts(d):
    return tuple((a,b,d-a-b) for a in range(d,-1,-1)
                 for b in range(min(a,d-a),-1,-1) if 0 <= d-a-b <= b)

@cache
def orbit(p):
    return tuple(set(permutations(p)))

def dom(p,r):
    return p[0] >= r[0] and p[2] <= r[2]  # equal degrees

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def primitive(v):
    den = lcm(*(Q(x).denominator for x in v))
    w = tuple(int(den*x) for x in v)
    g = reduce(gcd,w,0)
    return tuple(x//g for x in w), Q(g,den)

@cache
def squeeze(p):
    # Off-diagonal coefficient of t in the Jack eigenoperator:
    # (1/2) sum x_i^2 d_i^2 + t sum_{i<j}(x_i^2 d_i-x_j^2 d_j)/(x_i-x_j).
    c = Counter()
    for e in orbit(p):
        for i,j in combinations(range(3),2):
            h = e[i]-e[j]
            for s in range(1,h):
                f = list(e)
                f[i] -= s
                f[j] += s
                if f[0] >= f[1] >= f[2]:
                    c[tuple(f)] += h
    return c

@cache
def jack(p,t):
    t = Q(t)
    ps = parts(sum(p))
    def a(r): return sum(i*(i-1)//2 for i in r)
    def b(r): return 2*r[0]+r[1]
    c,dc = {},{}
    for r in ps:
        if r == p:
            c[r],dc[r] = Q(1),Q(0)
        elif dom(p,r):
            bp = b(p)-b(r)
            gap = a(p)-a(r)+t*bp
            s = sum(squeeze(u)[r]*v for u,v in c.items())
            ds = sum(squeeze(u)[r]*v for u,v in dc.items())
            c[r] = t*s/gap
            dc[r] = (s+t*ds-bp*c[r])/gap
    z = sum(len(orbit(r))*v for r,v in c.items())
    dz = sum(len(orbit(r))*v for r,v in dc.items())
    hook = prod((j+(3-i)*t)/(p[i]-1-j+t*(1+sum(a>j for a in p[i+1:])))
                for i in range(3) for j in range(p[i]))
    assert z == hook
    v = tuple(c.get(r,0)/z for r in ps)
    w = tuple((dc.get(r,0)-x*dz)/z for r,x in zip(ps,v))
    assert dot(w,[len(orbit(r)) for r in ps]) == 0
    return v,w

def name(p):
    return '('+','.join(str(a) for a in p if a)+')'

@cache
def structure(p,r):
    dest = {u:i for i,u in enumerate(parts(sum(p)+sum(r)))}
    counts = Counter()
    for e in orbit(p):
        for f in orbit(r):
            u = tuple(x+y for x,y in zip(e,f))
            if u in dest:
                counts[dest[u]] += 1
    return tuple(counts.items())

def multiply(d,v,h,w):
    out = [0]*len(parts(d+h))
    for p,x in zip(parts(d),v):
        if x:
            for r,y in zip(parts(h),w):
                if y:
                    xy = x*y
                    for i,c in structure(p,r):
                        out[i] += c*xy
    return tuple(out)

gens = []
for d in range(1,11):
    ps = parts(d)
    for p in ps:
        v = jack(p,2)[0]
        gens.append((d,False,name(p),*primitive(v)))
        for r in ps:
            if r != p and dom(p,r) and not any(
                u != p and u != r and dom(p,u) and dom(u,r) for u in ps
            ):
                gens.append((d,True,name(p)+'-'+name(r),
                             *primitive(sub(v,jack(r,2)[0]))))

def enumerate_products(d):
    rays,mult = {},Counter()
    def visit(h,v,s,ids,start,has_diff):
        if h == d:
            if has_diff:
                g = reduce(gcd,v,0)
                key = tuple(x//g for x in v)
                mult[key] += 1
                if key not in rays or len(ids)<len(rays[key][0]):
                    rays[key] = (ids,s*g)
            return
        for i in range(start,len(gens)):
            j,isd,_,w,t = gens[i]
            if h+j>d: break
            visit(h+j,multiply(h,v,j,w),s*t,ids+(i,),i,has_diff or isd)
    visit(0,(1,),Q(1),(),0,False)
    return rays,mult

def test(k):
    d = 2*k
    ps = parts(d)
    n = len(ps)
    lam,mu = (k+1,k-1,0),(k,k,0)
    def D(t,i):
        return sub(jack(lam,t)[i],jack(mu,t)[i])
    B = S.Matrix([jack(p,2)[0] for p in ps]).T
    T = B.inv()
    H = lcm(*(Q(x).denominator for x in T))
    M = [[int(x*H) for x in row] for row in T.tolist()]
    def transform(v):
        return tuple(dot(row,v) for row in M)
    dr = tuple(x/H for x in transform(D(2,1)))
    e = tuple(int(p==lam)-int(p==mu) for p in ps)
    assert transform(D(2,0)) == tuple(H*x for x in e)
    rays,mult = enumerate_products(d)
    vs = list(rays)
    X = [transform(v) for v in vs]
    norms = [max(map(abs,x)) for x in X]
    A = np.array([[a/s for a in x] for x,s in zip(X,norms)])
    der = np.array(dr,float)
    print('\nk =',k,'products =',sum(mult.values()),'unique rays =',len(vs),
          '\nmonomial order:',ps,flush=True)
    # q_p=L(J_p(2)) is an invertible change of dual monomial coordinates.
    # All rows annihilate evaluation at 1, so shifting/scaling into [0,1]
    # loses no separating functional.
    opt = linprog(der/max(abs(der)),A_ub=-A,b_ub=np.zeros(len(A)),
                  A_eq=[e],b_eq=[0],bounds=(0,1),method='highs-ds')
    assert opt.success,opt.message
    def certify(q):
        return dot(e,q)==0 and dot(dr,q)<0 and all(dot(x,q)>=0 for x in X)
    if opt.fun < -1e-10:
        q = tuple(Q(float(a)).limit_denominator(10**6) for a in opt.x)
        if not certify(q):
            active = [(e,0)]
            for j,a in enumerate(opt.x):
                if min(a,1-a)<1e-7:
                    active.append((tuple(int(i==j) for i in range(n)),round(a)))
            for i in np.argsort(abs(A@opt.x)):
                if abs(A[i]@opt.x)>1e-7: break
                active.append((X[i],0))
            rows,rhs = [],[]
            for row,b in active:
                if S.Matrix(rows+[row]).rank()>len(rows):
                    rows.append(row)
                    rhs.append(b)
                    if len(rows)==n: break
            assert len(rows)==n
            q = tuple(map(Q,S.Matrix(rows).inv()*S.Matrix(rhs)))
        assert certify(q)
        ell = tuple(map(Q,T.T*S.Matrix(q)))
        ell,_ = primitive(ell)
        der_value = dot(ell,D(2,1))
        assert dot(ell,D(2,0))==0 and der_value<0
        values = [dot(ell,v)*rays[v][1] for v in vs]
        assert min(values)>=0
        print('FEASIBLE; primitive L(m):',ell,
              '\nL(D(2)) = 0; L(Dprime(2)) =',der_value,
              '\nscale L by',-1/der_value,'for derivative -1',
              '\nzero products =',sum(mult[v] for v,x in zip(vs,values) if not x),
              'positive products =',sum(mult[v] for v,x in zip(vs,values) if x),
              flush=True)
        for m in range(1,1000):
            tau = 2+Q(1,2**m)
            val = dot(ell,D(tau,0))
            if val<0:
                print('tau =',tau,'L(D(tau)) =',val,flush=True)
                break
        else: raise ArithmeticError('dyadic search exhausted')
    else:
        # Exact alternative to a separator: D' = c D + sum_i b_i G_i,
        # with c unrestricted and b_i >= 0. Prefer short products.
        candidates = [i for i,x in enumerate(X)
                      if any(a != x[ps.index(lam)]*b for a,b in zip(x,e))]
        Aeq = np.column_stack([A[candidates].T,e])
        cost = [len(rays[vs[i]][0])**2 for i in candidates]+[0]
        sol = linprog(cost,A_eq=Aeq,b_eq=der/max(abs(der)),
                      bounds=[(0,None)]*len(candidates)+[(None,None)],method='highs-ds')
        assert sol.success,sol.message
        supp = [i for i,a in zip(candidates,sol.x[:-1]) if a>1e-10]
        cols = [S.Matrix(vs[i])*rays[vs[i]][1] for i in supp]+[S.Matrix(D(2,0))]
        target = S.Matrix(D(2,1))
        mat = S.Matrix.hstack(*cols)
        coeff,params = mat.gauss_jordan_solve(target)
        coeff = coeff.subs({v:0 for v in params})
        assert mat*coeff==target and all(x>=0 for x in coeff[:-1])
        print('INFEASIBLE; exact tangent decomposition: c D(2), c =',coeff[-1])
        for i,a in zip(supp,coeff):
            print(str(a),'*',' * '.join('['+gens[j][2]+']' for j in rays[vs[i]][0]))
        print('exact vector identity verified',flush=True)

for k in (3,4,5):
    test(k)
```
