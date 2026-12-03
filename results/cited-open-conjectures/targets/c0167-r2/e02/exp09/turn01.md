```python
from math import isqrt
import sympy as S

x, k, a, b = S.symbols("x k a b")
B = S.Matrix(6, 6, lambda i, j: int((i-j) % 6 in (0, 1, 5)))

def quotient(s):
    return B * S.diag(*s)

def degrees(s):
    return [s[i-1] + s[i] + s[(i+1) % 6] - 1 for i in range(6)]

print("Base shifted characteristic polynomial:", S.factor(B.charpoly(x).as_expr()))
print("Paired shifted characteristic polynomial:",
      S.factor(quotient((k,a,a,k,b,b)).charpoly(x).as_expr()))

# Check a trace certificate symbolically, with all six sizes independent.
s = S.symbols("s0:6")
Q = quotient(s)
twom = sum(v*d for v, d in zip(s, degrees(s)))
assert S.expand(S.trace(Q**2) - S.trace(Q) - twom) == 0
u, v, w, z = S.symbols("u v w z")  # four nonzero shifted eigenvalues, descending
defect = sum(t*t-t for t in (u,v,w,z)) - (u-1)**2 - v**2
cert = (u-v) + w*(w-1) + z*(z-1) - 1
assert S.expand(defect-cert) == 0
print("2m - lambda1^2 - (lambda2+1)^2 =", cert)
print("One vertex per fiber induces the base: interlacing bounds w and z.")

# Exact margin enclosures for near-balanced graphs before and after relaxing
# the pairs. Each radical is bounded by integer squaring, not floating point.
def margin(s):
    d = degrees(s)
    terms = [(s[i]*(s[i]-1)//2, d[i]**2) for i in range(6)]
    terms += [(s[i]*s[(i+1)%6], d[i]*d[(i+1)%6]) for i in range(6)]
    H = 10**15
    lower = sum(isqrt(e*e*H*H//p) for e,p in terms)
    q = S.Poly(S.cancel(quotient(s).charpoly(x).as_expr() / x**2), x)
    roots = [iv for iv,m in q.intervals(eps=S.Rational(1,H)) for _ in range(m)]
    lo, hi = roots[-2]
    return (S.floor(10**9*(S.Rational(lower,H)-hi)),
            S.ceiling(10**9*(S.Rational(lower+len(terms),H)-lo)))

for K in (10, 1000, 100000):
    for sizes in ((K,1,1,K,2,2), (K,1,2,K+1,1,3)):
        print(sizes, "bounds on 10^9 * (R-lambda2-1):", margin(sizes))
```
