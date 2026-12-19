```python
from functools import cache
from collections import Counter
from math import factorial, prod
import numpy as np
import sympy as S

mu = (5, 4, 3, 2) + (1,)*6
targets = [(3,)*j + (2,)*(10-2*j) + (1,)*j for j in (1, 2)]
cells = [(w-c, 1+sum(v >= c for v in mu[i+1:]))
         for i,w in enumerate(mu) for c in range(1,w+1)]
assert len(cells) == 20 and tuple(map(sum, zip(*cells))) == (20, 75)

# In ten variables P_(nu+(1^10)) = (x1 ... x10) P_nu, and the same
# identity holds for Schurs. Longer Schurs vanish; shorter Schurs cannot
# contribute to either target. Retain the cell factors of the ORIGINAL mu.
def strip(p):
    return tuple(v-1 for v in p if v > 1)
nu = strip(mu)
n = sum(nu)

def parts(n, cap):
    if not n:
        yield ()
    for i in range(1, min(n, cap)+1):
        for p in parts(n-i, i):
            yield (i,)+p

rho = list(parts(n, n))
basis = sorted(a for a in rho if all(sum(a[:i]) <= sum(nu[:i])
                                    for i in range(1,n+1)))
assert basis[-1] == nu
idx = [basis.index(strip(t)) for t in targets]

@cache
def chi(beta, r):
    if not r:
        return 1
    total = 0
    for i,b in enumerate(beta):
        c = b-r[0]
        if c < 0 or c in beta:
            continue
        new = tuple(sorted(beta[:i]+(c,)+beta[i+1:], reverse=True))
        total += (-1)**sum(c < v < b for v in beta)*chi(new, r[1:])
    return total

def beta(a):
    return tuple((a[i] if i < len(a) else 0)+n-1-i for i in range(n))
X = np.array([[chi(beta(a), r) for r in rho] for a in basis], dtype=object)
def z(r):
    return prod(v**m * factorial(m) for v,m in Counter(r).items())
weights = [factorial(n)//z(r) for r in rho]
assert np.array_equal((X*np.array(weights, dtype=object)) @ X.T,
                      factorial(n)*np.eye(len(basis), dtype=object))
p2 = [sum(v**2 for v in r) for r in rho]
p4 = [sum(v**4 for v in r) for r in rho]

def gram(w):
    return S.Matrix(((X[:-1]*np.array(w, dtype=object)) @ X.T).tolist())

def moments(k):
    # Remove the common exponential from (2.1). The regular Gram is
    # proportional to A0 + A2*u^2/24 + A4*u^4/5760 modulo u^6.
    w = [a*k**(n-len(r)) for a,r in zip(weights,rho)]
    g = [(1-k*k)*p for p in p2]
    A0 = gram(w)
    A2 = gram([a*b for a,b in zip(w,g)])
    A4 = gram([a*(5*b*b+2*(k**4-1)*p) for a,b,p in zip(w,g,p4)])
    inv = A0[:,:-1].inv(method="DM")
    v0 = (-inv*A0[:,-1]).col_join(S.Matrix([1]))
    v2 = (-inv*(A2*v0)).col_join(S.Matrix([0]))
    v4 = (-inv*(A4*v0+10*A2*v2)).col_join(S.Matrix([0]))
    assert A0*v0 == S.zeros(len(basis)-1,1)
    b = [a+k*l for a,l in cells]
    assert sum(x-1 for x in b) == 75*k
    L = prod(b)
    U = sum(x*x-1 for x in b)
    V = 5*U*U-2*sum(x**4-1 for x in b)
    return [(L*v0[i], L*(v2[i]+U*v0[i])/12,
             L*(v4[i]+10*U*v2[i]+V*v0[i])/240) for i in idx]

rows = [moments(k) for k in range(1,26)]
for k in (1,2,3,4,5,25):
    print("k =", k, "triples (M0,M2,M4) for j=1,2:", rows[k-1])

K = S.symbols("k")
def poly(x):
    return S.Poly(x, K, domain=S.QQ)
def interpolate(vals, degree):
    vals = list(vals)
    ans, term = poly(0), poly(1)
    for i in range(degree+1):
        ans += term*vals[0]
        vals = [b-a for a,b in zip(vals, vals[1:])]
        term = (term*poly(K-i-1)).mul_ground(S.Rational(1,i+1))
    assert not any(vals)
    return ans

for j in (1,2):
    ms = [interpolate([row[j-1][i] for row in rows], 20+r)
          for i,r in enumerate((0,2,4))]
    for m in ms:
        print("j =", j, "moment:", S.factor(m.as_expr()))
    a,b,c = ms
    h2 = poly(75**2*K**2)
    for name,f in zip(("M0","M2","M4","M0*M4-M2^2","H^2*M0-4*M2","H^2*M2-4*M4"),
                      (a,b,c,a*c-b*b,h2*a-4*b,h2*b-4*c)):
        if f.is_zero:
            print("j =", j, name, "identically zero")
            continue
        roots = f.intervals(inf=1, eps=S.Rational(1,32))
        # Sample both sides of each isolated root, including any integer
        # inside its interval. The sign is constant between consecutive roots.
        samples = {1,2}
        for (lo,hi),mult in roots:
            samples.update(range(max(1,int(S.floor(lo))-1),int(S.ceiling(hi))+2))
        bad = [(k,f.eval(k)) for k in sorted(samples) if f.eval(k)<0]
        zeros = [k for k in sorted(samples) if f.eval(k)==0]
        print("j =", j, name, "degree", f.degree(), "roots on [1,inf):", roots,
              "integer zeros:", zeros, "negative witnesses:", bad)
```
