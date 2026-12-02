```python
from functools import cache
import sympy as sp

q, n = sp.symbols("q n")
Q = lambda a: sp.Poly(a, q, domain=sp.ZZ)
zero, one, X = Q(0), Q(1), Q(q)

@cache
def G(k, j):
    if not 0 <= j <= k:
        return zero
    if j == 0 or j == k:
        return one
    return G(k-1, j-1) + X**j * G(k-1, j)

def gamma(r, added):
    @cache
    def flags(k, mask):
        if not mask:
            return one, one, one  # P, E, B
        j = mask.bit_length()
        p, e, b = flags(j, mask ^ (1 << (j-1)))
        g = G(k, j)
        h = G(k-2, j-2)
        return (g*p,
                (g-h)*p + h*e + added*X**(2*j-2)*G(k-2, j-1)*b,
                G(k-1, j)*p + G(k-1, j-1)*b)

    full = (1 << (r-1)) - 1
    beta = [flags(r, m)[1] for m in range(full+1)]
    for i in range(r-1):
        bit = 1 << i
        for m in range(full+1):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    ans = [zero]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not s & (s << 1):
            ans[s.bit_count()] += beta[full ^ s]
    return ans

for r in (5, 6):
    v, w = gamma(r, 1), gamma(r, 2)
    base = [2*a-b for a,b in zip(v,w)]
    slope = [b-a for a,b in zip(v,w)]
    assert base == gamma(r, 0)
    a,b,c = base
    u,vv,w = slope
    disc = [b*b-4*a*c, 2*b*vv-4*(a*w+u*c), vv*vv-4*u*w]
    print("rank", r, "gamma = base + n*slope (ascending powers)")
    for name, row in [("base",base),("slope",slope),("disc by powers of n",disc)]:
        print(name, [sp.factor(p.as_expr()) for p in row])
    print("disc coefficients strictly positive for q>=2 via shift:",
          [p.eval(2)>0 and all(c>=0 for c in p.shift(2).all_coeffs()) for p in disc])
    print("q=2 gamma:", [p.eval(2)+n*s.eval(2) for p,s in zip(base,slope)])
    if r == 5:
        A,B,C = [p.eval(2)+n*s.eval(2) for p,s in zip(base,slope)]
        print("q=2 quartic (a,b,c):", A, sp.expand(4*A+B), sp.expand(6*A+2*B+C))
        print("q=2 discriminant:", sp.expand(B**2-4*A*C))
```
