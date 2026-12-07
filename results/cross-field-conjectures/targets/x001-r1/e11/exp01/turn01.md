```python
from itertools import product, combinations, permutations
from fractions import Fraction as Q
from math import isqrt, lcm
import numpy as np
from scipy.optimize import linprog

# Slopes are k/2. Optimizing each free unit vector analytically gives
# sqrt((h.k^2)^2 + 16(h.k)^2)/4 for a unit-weight ray h.
B = 2**18
D = 4*B
grid = (-6, -4, -2, -1, 0, 1, 2, 4, 6)

def rays(n):
    h = []
    for i,j in combinations(range(n), 2):
        v = [0]*n
        v[i],v[j] = 1,-1
        h.append(tuple(v))
    if n == 4:
        h += sorted(v for v in set(permutations((1,1,-1,-1))) if v[0] == 1)
    return np.array(h, dtype=int)

def lists(n):
    return [p for p in combinations(grid, n) if p <= tuple(-v for v in p[::-1])]

def side(k, H):
    a = np.array(k, dtype=int)
    z = (H@(a*a))**2 + 16*(H@a)**2
    lo = np.array([isqrt(int(v)*B*B) for v in z])
    hi = lo + (lo*lo != z*B*B)
    return lo,hi

def common(v):
    f = [Q(float(x)).limit_denominator(1024) for x in v]
    den = lcm(*(x.denominator for x in f))
    # Use arbitrary-precision integers if reconstruction produced a large LCM.
    return np.array([x.numerator*(den//x.denominator) for x in f],
                    dtype=object if den > 10**6 else np.int64), den

for n,m in [(3,3),(3,4),(4,4)]:
    H,J = rays(n),rays(m)
    nr,ns = len(H),len(J)
    dim = n*m+nr+ns
    eq = np.r_[np.ones(n*m,dtype=int), np.zeros(nr+ns,dtype=int)]
    A = []
    for tail in product((-1,1), repeat=n-1):
        s = np.array((1,)+tail)
        for t in product((-1,1), repeat=m):
            if np.all(s==1) and len(set(t))==1:
                continue  # fixed by the normalization
            A.append(np.r_[np.outer(s,t).ravel(), abs(H@s), abs(J@t)])
    A = np.array(A)
    bounds = [(None,None)]*(n*m)+[(0,None)]*(nr+ns)
    left,right = lists(n),lists(m)
    hs,js = {p:side(p,H) for p in left},{q:side(q,J) for q in right}
    bestlo = besthi = None
    strict_hi = None
    count = cert_le_one = exact_ties = better_chsh = 0
    widest_gain = None
    for p,q in product(left,right):
        if n==m and q<p:
            continue
        p2,q2 = np.square(p),np.square(q)
        core = -B*(p2[:,None]+q2).ravel()
        cl = np.r_[core,hs[p][0],js[q][0]]
        cu = np.r_[core,hs[p][1],js[q][1]]
        sol = linprog(-cu/D, A_ub=A, b_ub=np.ones(len(A)),
                      A_eq=eq[None,:], b_eq=[1], bounds=bounds, method="highs-ds")
        assert sol.success, sol.message
        x,xd = common(sol.x)
        assert eq@x==xd and max(A@x)<=xd and min(x[n*m:])>=0
        low = Q(int(cl@x), D*xd)

        # Rational dual certificate. Any residual is charged using |P_ij|<=1
        # and 0<=weight<=1, consequences of beta_C=1 by sign averaging.
        dual,dd = common(np.r_[np.maximum(0,-sol.ineqlin.marginals),
                                -sol.eqlin.marginals]*D)
        la,mu = dual[:-1],dual[-1]
        assert min(la)>=0
        residual = cu*dd-A.T@la-mu*eq
        fix = sum(abs(residual[:n*m]))+sum(np.maximum(0,residual[n*m:]))
        up = Q(int(sum(la)+mu+fix),D*dd)
        assert low<=up

        # Upper bound on all single planted CHSH blocks and single entries.
        ch = max([int(-2*B*(min(p2)+min(q2)))] +
                 [int(hs[p][1][k]-B*(p2[i]+p2[j]+2*min(q2)))
                  for k,(i,j) in enumerate(combinations(range(n),2))] +
                 [int(js[q][1][k]-B*(q2[i]+q2[j]+2*min(p2)))
                  for k,(i,j) in enumerate(combinations(range(m),2))])
        gain = low-Q(ch,2*D)
        if widest_gain is None or gain>widest_gain[0]:
            widest_gain=(gain,p,q,low,up)
        count+=1
        cert_le_one+=up<=1
        exact_ties+=low==up==1
        better_chsh+=gain>0
        if bestlo is None or low>bestlo[0]: bestlo=(low,p,q)
        if besthi is None or up>besthi[0]: besthi=(up,p,q)
        if up<1 and (strict_hi is None or up>strict_hi[0]):
            strict_hi=(up,low,p,q)
        if low>1:
            print("POSITIVE: k=2*slopes",p,q,"ray orders",H.tolist(),J.tolist(),
                  "vertex",x.tolist(),xd,"score lower",low,flush=True)
            raise SystemExit
    print((n,m),"pairs",count,"certified <=1",cert_le_one,"exactly 1",exact_ties,
          "best lower",bestlo,"best upper",besthi,"closest certified strict",strict_hi,
          "certified improvements over CHSH",better_chsh,"largest gain",widest_gain,flush=True)
```
