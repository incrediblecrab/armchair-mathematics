```python
from fractions import Fraction as R
from functools import cache
from itertools import combinations
from math import comb, factorial
from collections import Counter
import sympy as sp

x, y, s, A, B, Lx, Ly = sp.symbols("x y s A B Lx Ly")
X, Y = 1-x, 1-y
u, v = 1/X, 1/Y
D = 1-X*Y
# A=X^r, B=Y^r, Lx=log(u), Ly=log(v), r=m-1.
def dS(a, ar, loga):
    return ar*loga/(a-1)

du = dS(u, 1/A, Lx)
dv = dS(v, 1/B, Ly)
duv = dS(u*v, 1/(A*B), Lx+Ly)
ordered = (duv-du)/(v-1) - (duv-dv)/(u-1)
normalized = (x-y)*(Lx+Ly)/D - B*Lx + A*Ly
assert sp.cancel(x*y*A*B/(X*Y)*ordered - normalized) == 0

# -log(1-D)/D = integral_0^1 da/(1-a*D).
# After x extraction set s=(1-a)/(1-a*y).
a = (1-s)/(1-s*y)
assert sp.cancel(a*Y/(1-a*y) - (1-s)) == 0
assert sp.cancel((1-a)/(1-a*y) - s) == 0
assert sp.cancel(-sp.diff(a,s)/(1-a*y) * (1-y*a*Y/(1-a*y))
                 - (1-(1-s)*y)/(1-s*y)) == 0
print("Symbolic ordered-derivative and beta substitution residuals: 0")

def sg(n):
    return -1 if n % 2 else 1

@cache
def powcoef(d, n):
    if n < 0:
        return 0
    if d < 0:
        return comb(n-d-1, n)
    return sg(n)*comb(d,n) if n <= d else 0

@cache
def logcoef(d, n):
    return sum((R(powcoef(d,j), n-j) for j in range(n)), R(0))

@cache
def T(i, j):
    if min(i,j) < 0:
        return R(0)
    # [x^i y^j] sum_k (x+y-xy)^k/(k+1)
    return sum(R(sg(h)*comb(i+j-h,i)*comb(i,h), i+j-h+1)
               for h in range(min(i,j)+1))

@cache
def closed(W,e,p,i,b):
    d, r = p+1-i, e-p-1
    main = sum(powcoef(p,j)*powcoef(d,k)*
               (T(W-j-1,b-k)-T(W-j,b-k-1))
               for j in range(p+1) for k in range(b+1))
    endpoint_u = -powcoef(d+r,b)*logcoef(p,W)
    endpoint_v = powcoef(p+r,W)*logcoef(d,b)
    return main + endpoint_u + endpoint_v

@cache
def moment(W,p,k=0,h=0):
    return R(factorial(p+k)*factorial(W-p-1+h), factorial(W+k+h))

@cache
def beta(W,p,i,b):
    d = p+1-i
    return (powcoef(d,b)*moment(W,p) +
            sum(powcoef(d,j)*(2*moment(W,p,b-j)-moment(W,p,b-j-1))
                for j in range(b)))

def parts(w):
    return [t for k in range(w+1)
            for t in combinations(range(w,0,-1),k)]

def strict_chains(lam, mu):
    w = lam[0]
    def diagram(t):
        return sum(((1 << b)-1) << (j*(w+1)) for j,b in enumerate(t))
    lo, hi = diagram(mu), diagram(lam)
    masks = sorted((z for t in parts(w) if (z:=diagram(t)) & lo == lo
                    and z & hi == z), key=int.bit_count)
    pred = [[j for j in range(i) if masks[j] & z == masks[j]]
            for i,z in enumerate(masks)]
    dp = [1] + [0]*(len(masks)-1)
    counts = []
    for _ in range(sum(lam)-sum(mu)):
        dp = [sum(dp[j] for j in js) for js in pred]
        counts.append(dp[-1])
    return counts

def chain_linear(c):
    return sum(R(sg(j),j+1)*v for j,v in enumerate(c))

nrows = 0
for W in range(2,15):
    for e in range(2,W+1):
        for p in range(e-1):
            assert sg(p)*logcoef(p,W) == moment(W,p)
            for i in range(2,e+1):
                for b in range(e-i+1,W-i+2):
                    got, want = sg(p)*closed(W,e,p,i,b), beta(W,p,i,b)
                    if got != want:
                        lam = (W,) + tuple(b+i-j for j in range(2,i+1)) + tuple(range(e-i,0,-1))
                        mu = tuple(range(p,0,-1))
                        c = strict_chains(lam,mu)
                        print("FIRST ROW DISCREPANCY", W,e,p,i,b,got,want,
                              "shape",lam,mu,"strict chains",c,"linear",chain_linear(c))
                        raise SystemExit
                    nrows += 1
print("Exact row coefficients compared:", nrows)

def audit(lam,mu):
    W,e,p = lam[0],len(lam),len(mu)
    m = e-p
    b = (0,)+lam
    rows = range(2,e+1)
    a = {i:mu[i-2] if i<=p+1 else 1 for i in rows}
    h, g = {}, {e+1:{}}
    for i in reversed(rows):
        # Solve h^T M = (0,...,0,1,-1,1,...) for the actual pivot matrix.
        h[i] = (sg(i-p-2) if i>=p+2 else 0) - sum(
            h[j]*comb(b[j]-a[i]+j-i,j-i) for j in range(i+1,e+1)
            if b[j]>=a[i])
        total = int(i>=p+2)
        g[i] = {}
        for z in range(a[i],b[i]+1):
            g[i][z] = total
            total += g[i+1].get(z,0)
        assert h[i] == sg(i-p-2)*g[i][b[i]], (lam,mu,i,h,g)
    wedge = sg(p)*((m%2)*logcoef(p,W) +
                   sum(h[i]*closed(W,e,p,i,b[i]) for i in rows))
    def weighted(k,d=0):
        return 2*moment(W,p,k+1,d)-moment(W,p,k,d)
    integrated = moment(W,p) + sum(v*weighted(z-1) for z,v in g[p+2].items())
    for d in range(p):
        i = p+1-d
        integrated -= g[i][b[i]]*weighted(b[i]-1-d,d)
    c = strict_chains(lam,mu)
    exact = chain_linear(c)
    bound = R(1,2**W*(W-p))
    if not (wedge == integrated == exact and exact >= bound):
        print("FIRST SHAPE DISCREPANCY",lam,mu,"cofactors",h,"wedge",wedge,
              "profile integral",integrated,"bound",bound,"chains",c,"linear",exact)
        raise SystemExit
    return c,exact,bound,[h[i] for i in rows]

P = parts(6)
by_m = Counter()
for lam in P:
    for mu in P:
        p = len(mu)
        m = len(lam)-p
        if m<2 or any(mu[j]>=lam[j] or mu[j]>lam[j+1] for j in range(p)):
            continue
        audit(lam,mu)
        by_m[m] += 1
print("Connected, nonempty-row shape audits through W=6, by m:", sorted(by_m.items()))
for lam,mu in [((3,2,1),(2,)), ((4,3,2,1),(2,)), ((7,5,2,1),(3,1))]:
    c,exact,bound,h = audit(lam,mu)
    print("shape",lam,mu,"cofactors",h,"strict chains",c,"linear",exact,"bound",bound)
```
