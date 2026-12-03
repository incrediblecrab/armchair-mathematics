```python
from math import comb
from fractions import Fraction
import sympy as s

n, t, a = s.symbols("n t a", integer=True)

# For t >= 6 and n >= t+2, the two-step counts at weights 2 and 4
# are 2+2*C(n-2,t-1) and 6*C(n-4,t-2). Certify the binomial ratio > 3.
den = (t-1)*(n-t-1)
gap = (n-2)*(n-3) - 3*den
positive_form = (n-2)*(n-6) + 3*(n-2*t)**2
assert s.expand(4*gap - positive_form) == 0
print("4 * binomial-ratio gap numerator =", positive_form)

# For t=2, eigenvalues on characters of weight a and their gap from lambda(1).
x = n-2*a
lam = x + (x*x-n)/2
print("t=2: theta1 =", s.factor(lam.subs(a,1)),
      "; theta1-lambda(a) =", s.factor(lam.subs(a,1)-lam))

def C(m, j):
    return comb(m, j) if 0 <= j <= m else 0

def walks(n, t, h):
    return (2*(h == 2) + 2*(n-h)*(h == t-1) + 2*h*(h == t+1)
            + (C(h,h//2)*C(n-h,t-h//2) if h%2 == 0 else 0))

for n0,t0 in [(5,4),(6,4),(6,5)]:
    weights = (1,t0) if n0 >= t0+2 else (2,n0)
    print("local rejection", (n0,t0), [(h,walks(n0,t0,h)) for h in weights])

# Independent vertex-level check for every exceptional survivor.
for n0,t0 in [(4,3),(5,3),(7,5),(8,5)]:
    V = range(1 << n0)
    S = [v for v in V if v.bit_count() in (1,t0)]
    depth = {0:0}
    layers = [[0]]
    while True:
        L = {v^g for v in layers[-1] for g in S} - depth.keys()
        if not L:
            break
        depth.update(dict.fromkeys(L,len(layers)))
        layers.append(sorted(L))
    assert len(depth) == len(V)
    rows = []
    for i,L in enumerate(layers):
        signatures = {tuple(sum(depth[v^g] == j for g in S) for j in (i-1,i,i+1))
                      for v in L}
        assert len(signatures) == 1
        rows.append(signatures.pop())
    spec = {sum((-1)**((v&g).bit_count()) for g in S) for v in V}
    theta = sorted(spec)[-2]
    u = [Fraction(1)]
    for i,(c,aa,b) in enumerate(rows[:-1]):
        u.append(((theta-aa)*u[i] - (c*u[i-1] if i else 0))/b)
    c,aa,b = rows[-1]
    assert (theta-aa)*u[-1] == c*u[-2]
    R = [i*i*(1-u[1])/(1-u[i]) for i in range(1,len(u))]
    print((n0,t0), "b", [r[2] for r in rows[:-1]], "c", [r[0] for r in rows[1:]],
          "theta1", theta, "R", list(map(str,R)))
```
