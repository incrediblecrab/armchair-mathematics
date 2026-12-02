```python
from functools import cache
from math import comb
import sympy as sp

q, m = 17, 4
n = q**m

@cache
def G(d, u):
    if not 0 <= u <= d:
        return 0
    if u == 0 or u == d:
        return 1
    return G(d - 1, u) + q**(d - u) * G(d - 1, u - 1)

def ordinary_at_top(u, v):
    # Classify U <= K^2 by k = dim(U intersect (0 x K)).
    # Choose the vertical kernel, the first projection W, and a map
    # from W to K modulo the vertical kernel.
    strata = [G(m, k) * G(m, u-k) * q**((m-k)*(u-k))
              for k in range(u+1)]
    assert sum(strata) == G(2*m, u)
    if u + v == 4 and v <= 1:
        # Exactly the k=0 stratum is absorbed. For (4,0), all maps
        # K -> K occur. For (3,1), fixing the label z, the remaining
        # three coefficients realize all maps W -> K: restriction is
        # injective by the q^2 root bound, and both sets have size n^3.
        return comb(n, v) * sum(strata[1:])
    return comb(n, v) * sum(strata)

ordinary = [(u, r-u) for r in range(5) for u in range(r+1)]
block, top = "block", "top"
types = ordinary + [block, top]
rank = [sum(t) for t in ordinary] + [4, 5]
N = sp.eye(len(types))

# Rows are upper flats; each entry counts lower flats of a given type
# for ONE fixed upper flat. Thus convolution is reverse matrix product.
for j, upper in enumerate(types):
    for i, lower in enumerate(types[:j]):
        if rank[i] >= rank[j]:
            continue
        if lower == block:
            assert upper == top
            N[j, i] = n**4
        else:
            u, v = lower
            if upper == top:
                N[j, i] = ordinary_at_top(u, v)
            else:
                d, s = (m, 1) if upper == block else upper
                N[j, i] = G(d, u) * comb(s, v)

mu = N.inv()
x = sp.symbols("x")
def poly(expr):
    return sp.Poly(expr, x, domain=sp.ZZ)

# chi = mu * zeta^rev. In the summand with intermediate type k,
# reversal changes x^(rank[j]-rank[k]) to x^(rank[k]-rank[i]).
# Solve (-reduced_kernel) h = e_bottom for the bottom column.
h = [poly(1)]
for j in range(1, len(types)):
    value = poly(0)
    for i in range(j):
        kernel = (-1)**(rank[j]-rank[i]) * sum(
            N[j, k] * mu[k, i] * x**(rank[k]-rank[i])
            for k in range(i, j+1)
        )
        value += poly(kernel).exquo(poly(x-1)) * h[i]
    h.append(value)

H = h[-1]
a = H.nth(0)
b = H.nth(1) - 4*a
c = H.nth(2) - 6*a - 2*b
assert H == poly(a*(1+x)**4 + b*x*(1+x)**2 + c*x**2)
print("H coefficients (ascending):", H.all_coeffs()[::-1])
print("a, b, c:", a, b, c)
print("b^2 - 4ac:", b*b - 4*a*c)
print("H(-1):", H.eval(-1))
print("exact real-root count:", H.count_roots(-sp.oo, sp.oo))
```
