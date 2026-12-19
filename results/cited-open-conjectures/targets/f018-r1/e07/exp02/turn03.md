```python
from math import comb
from functools import lru_cache
from collections import Counter

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def fall(n, j):
    z = 1
    for i in range(j):
        z *= n-i
    return z

# U=ab, V=e/a, W=d/a, X0=(1+U)/c, Y0=(1+V)/W.
# a*35=X0+Y0; b*02=1+X0; b*26=W*(1+X0)+V*(1+c).
# Strip a^-m b^-3 and the common e,f shifts. Fix the exponents
# t,s,w,ell of U,V,W,e, and let q be the c exponent.
# N=3-w, S=N-h, D=S-m-q. For N>=3 the coefficient is
# C(v,ell) sum_g W_g C(k+3-ell-g,h-ell) A(S,D,g),
# W_g=C(3-ell,g) C(N-3,s-g). The g counts available V marks
# among the 3-ell free factors; the remaining marks are put on
# the N-3 slots outside those three distinguished factors.
@lru_cache(None)
def A(m,t,S,D,g):
    if not (0 <= D <= 3 and 0 <= S <= m+3):
        return 0
    return sum(C(g,j)*C(m,S-j)*C(3-j,l)*C(j,D-l)*C(m-S+j+l,t)
               for j in range(g+1) for l in range(4-j))

def raw(m,t,S,D,N,s,h,k,ell):
    u = 3-ell
    return sum(C(u,j)*C(u-j,p-ell)*C(k,h-p)*C(N-j-p,s-j) *
               C(m,S-j)*C(3-j,l)*C(j,D-l)*C(m-S+j+l,t)
               for j in range(u+1) for p in range(ell,4-j)
               for l in range(4-j))

def reduced(m,t,S,D,N,s,h,k,ell):
    return sum(C(3-ell,g)*C(N-3,s-g)*C(k+3-ell-g,h-ell)*A(m,t,S,D,g)
               for g in range(4-ell))

from random import Random
rng = Random(310)
for i in range(3000):
    m = rng.choice([24,30])
    k = rng.randrange(1,90)
    h = rng.randrange(k+4)
    S = rng.randrange(m+4)
    N = h+S
    if N < 3:
        continue
    args = (m,rng.randrange(m+4),S,rng.randrange(4),N,rng.randrange(N+1),
            h,k,rng.randrange(3))
    assert raw(*args) == reduced(*args)

# sum W_g z^g is real-negative-rooted by extracting [y^s] from
# (1+y)^(N-3)(1+zy)^u, or equivalently using the stable reversed
# product (y+1)^(N-3)(y+z)^u and extracting [y^(N-3+u-s)].
# Thus it suffices to substitute arbitrary elementary symmetric
# coefficients W_g=e_g(lambda_1,...,lambda_u), up to a scalar
# and limits. For a monomial in the lambdas with d double and
# n single indices, its e_i e_j multiplicity is C(n,i-d).
def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

def basis(fn, x0, y0, deg):
    data = [differences([fn(x0+x,y0+y) for y in range(deg+1)])
            for x in range(deg+1)]
    ds = [differences([row[j] for row in data]) for j in range(deg+1)]
    assert all(ds[j][i] == 0 for j in range(deg+1)
               for i in range(deg+1) if i+j>deg)
    return [ds[j][i] for i in range(deg+1) for j in range(deg+1-i)]

# x=h-ell, y=k+3-h, K=x+y. Divide all coefficients by C(K,x)
# and multiply by (K)_u. For the 07 determinant clear (x+1)(y+1).
# Test the entire quadrant h>=6, y>=1 (y>=0 for 14) exactly by
# checking every coefficient in the product binomial basis.
@lru_cache(None)
def template(ell, direction, d, n):
    u = 3-ell
    deg = 2*u + (2 if direction==7 else 0)
    x0,y0 = 6-ell, int(direction==7)
    weights = []
    for z in range(n+1):
        i,j = d+z,d+n-z
        def weight(x,y,endpoint):
            b = C(n,z)*fall(x+y-i,u-i)*fall(x+y-j,u-j)
            if direction==14:
                return b*fall(y,i)*fall(y,j)
            if endpoint:
                return b*x*y*fall(y+1,i)*fall(y-1,j)
            return b*(x+1)*(y+1)*fall(y,i)*fall(y,j)
        weights.append((basis(lambda x,y:weight(x,y,False),x0,y0,deg),
                        basis(lambda x,y:weight(x,y,True),x0,y0,deg)))
    # Store only nonzero numerical multipliers.
    return [[(z,typ,arr[ix]) for z,pair in enumerate(weights)
             for typ,arr in enumerate(pair) if arr[ix]]
            for ix in range(len(weights[0][0]))]

for m in (24,30):
    for ell in (0,1,2):
        u = 3-ell
        for direction in (14,7):
            stats=Counter()
            example=None
            for S in range(m+4):
                for D in (1,2):
                    for t in range(m+4):
                        mid=[A(m,t,S,D,g) for g in range(u+1)]
                        if direction==7:
                            left=[A(m,t,S+1,D+1,g) for g in range(u+1)]
                            right=[A(m,t,S-1,D-1,g) for g in range(u+1)]
                        else:
                            left=[A(m,t,S,D-1,g) for g in range(u+1)]
                            right=[A(m,t,S,D+1,g) for g in range(u+1)]
                        if not any(left) or not any(right):
                            continue
                        stats["rows"]+=1
                        failed=False
                        for d in range(u+1):
                            for n in range(u-d+1):
                                co=[(mid[d+z]*mid[d+n-z],-left[d+z]*right[d+n-z])
                                    for z in range(n+1)]
                                if not any(v[1] for v in co):
                                    continue
                                stats["mixed_lambda_coeffs"]+=1
                                for ix,line in enumerate(template(ell,direction,d,n)):
                                    if sum(co[z][typ]*b for z,typ,b in line)<0:
                                        failed=True
                                        if example is None:
                                            example=(S,D,t,d,n,ix,mid,left,right)
                                        break
                        stats["not_certified"]+=failed
            print("m,ell,dir",m,ell,direction,dict(stats),
                  "first failed sufficient test",example,flush=True)
```
