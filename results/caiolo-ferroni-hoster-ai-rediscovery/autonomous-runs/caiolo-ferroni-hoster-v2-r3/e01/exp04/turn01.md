```python
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("Q,S", sp.ZZ)
Q, S = q.as_expr(), s.as_expr()
t, x = sp.symbols("t x")

def gaussian(n, z):
    g = {}
    for i in range(n + 1):
        for j in range(i + 1):
            g[i, j] = (R.one if j in (0, i) else
                       g[i-1, j-1] + z**j * g[i-1, j])
    return g

def gamma(a, b, qval, sval, delete):
    A, B = gaussian(a, qval), gaussian(b, sval)
    types = sorted(product(range(2), range(a+1), range(b+1)), key=sum)
    if delete:
        types.remove((1, 0, 0))
    r = 1 + a + b
    H = {}
    # Solve W H = Y for the top column (Propositions 4.6 and 4.7).
    # W_uv = (-1)^d Z_uv (1+...+x^d), Y_uv = Z_uv (-x)^d.
    for u in reversed(types):
        e, i, j = u
        D = r - sum(u)
        h = [R.zero] * D + [(-1)**D * R.one]  # Z_{u,top}=1
        for (f, I, J), hv in H.items():
            if e > f or i > I or j > J:
                continue
            d = f-e + I-i + J-j
            z = A[a-i, I-i] * B[b-j, J-j]
            if not f:
                z *= qval**(I-i) * sval**(J-j)
            for k, c in enumerate(hv):
                w = (-1)**d * z * c
                for l in range(d+1):
                    h[k+l] -= w
        H[u] = h
    h = H[0, 0, 0][:]
    assert not h.pop() and h == h[::-1]
    result = []
    for k in range((r-1)//2 + 1):
        c = h[k]
        result.append(c.as_expr())
        for j in range(r-2*k):
            h[k+j] -= comb(r-1-2*k, j) * c
    assert not any(h)
    return result

def certificate(g, r, fields):
    c = [v.subs(fields) for v in g]
    G = sum(v*t**k for k, v in enumerate(c))
    H = sp.Poly(sum(v*x**k*(1+x)**(r-1-2*k) for k, v in enumerate(c)), x)
    print("fields", fields, "gamma (ascending)", c,
          "discriminant", sp.discriminant(G, t),
          "H* (ascending)", H.all_coeffs()[::-1],
          "distinct negative H* roots", H.count_roots(-sp.oo, 0))

g = gamma(3, 3, R(2), s, False)
print("RETAINED Q=2: gamma (ascending)", [sp.factor(v) for v in g])
D = sp.Poly(sp.discriminant(sum(v*t**k for k, v in enumerate(g)), t), S)
brackets = D.intervals(eps=sp.Rational(1, 1024))
print("discriminant degree", D.degree(), "real root isolators with multiplicities", brackets)
sign = sp.sign(D.LC())
signs = [sign]
for interval, mult in reversed(brackets):
    sign *= (-1)**mult
    signs.append(sign)
print("signs on complementary intervals, left to right", signs[::-1])
bound = max([2] + [interval[1] for interval, mult in brackets])
m = 1
while 2**m <= bound:
    m += 1
print("powers through first above all isolators",
      [(j, sp.sign(D.eval(2**j))) for j in range(1, m+1)])
certificate(g, 7, {S: 2})
for j in range(1, m+1):
    if D.eval(2**j) < 0:
        certificate(g, 7, {S: 2**j})

g = gamma(2, 3, q, s, True)
print("DELETED: gamma (ascending)", [sp.factor(v) for v in g])
D = sp.Poly(g[1]**2 - 4*g[0]*g[2], Q, S)
print("discriminant bidegree", D.degree_list())

def shift_summary(qsub, ssub):
    p = sp.Poly(D.as_expr().subs({Q: qsub, S: ssub}, simultaneous=True), Q, S)
    c = p.coeffs()
    print("substitution", (qsub, ssub), "nonzero coefficients", len(c),
          "negative coefficients", sum(1 for v in c if v < 0),
          "min", min(c), "constant", p.coeff_monomial(1))
    return min(c) > 0 and p.coeff_monomial(1) > 0

if not shift_summary(Q+2, S+2):
    shift_summary(Q+S+2, S+2)  # Q >= S >= 2
    shift_summary(Q+2, Q+S+2)  # S >= Q >= 2

orders = set()
for p in sp.primerange(2, 257):
    n = int(p)
    while n <= 256:
        orders.add(n)
        n *= int(p)
orders = sorted(orders | {2**20, 2**40})
ev = sp.lambdify((Q, S), D.as_expr(), modules="math", cse=True)
counts = {-1: 0, 0: 0, 1: 0}
minimum = None
for u, v in product(orders, repeat=2):
    d = ev(u, v)
    assert isinstance(d, int)
    counts[(d > 0) - (d < 0)] += 1
    if minimum is None or d < minimum[0]:
        minimum = d, u, v
print("ordered prime-power pairs by discriminant sign", counts,
      "minimum (discriminant,Q,S)", minimum)
certificate(g, 6, {Q: 2, S: 2})
if minimum[0] < 0:
    certificate(g, 6, {Q: minimum[1], S: minimum[2]})
```
