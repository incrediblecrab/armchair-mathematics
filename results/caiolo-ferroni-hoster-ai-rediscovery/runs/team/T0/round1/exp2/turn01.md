```python
from functools import cache
from math import comb
from itertools import product
import sympy as sp

q = sp.symbols("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one = Q**0
zero = 0*Q

@cache
def gaussian(n, k):
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k) + Q**(n-k)*gaussian(n-1, k-1)

@cache
def multiplicity(a, b, i, j):
    return int(gaussian(a, i).eval(2))*gaussian(b, j)

def row(a, b, rank, augmented):
    # Combining 4.6 and 4.7 cancels the last x-power of each kernel for H*.
    out = [zero]*(rank + int(augmented))
    for i, j in product(range(a+1), range(b+1)):
        d = rank-i-j
        if d <= 0:
            continue
        w = (-1)**(d+1)*multiplicity(a, b, i, j)
        for k, f in enumerate(F(i, j)):
            term = w*f
            for s in range(d + int(augmented)):
                out[k+s] += term
    return tuple(out)

@cache
def F(i, j):
    return row(i, j, i+j, True) if i+j else (one,)

@cache
def flags(a, b, mask):
    if not mask:
        return one
    rank = mask.bit_length()
    rest = mask ^ (1 << (rank-1))
    return sum((multiplicity(a, b, i, rank-i)*flags(i, rank-i, rest)
                for i in range(max(0, rank-b), min(a, rank)+1)), zero)

def flag_gamma(a, b, r):
    full = (1 << (r-1))-1
    beta = [flags(a, b, m) for m in range(full+1)]
    for j in range(r-1):
        bit = 1 << j
        for m in range(full+1):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [zero]*4
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return g

def root_certificate(p):
    # Descartes isolation on q=2+y, y>0; test the endpoint separately.
    if p.is_zero:
        return ("identically zero",)
    c = [int(v) for v in p.shift(2).all_coeffs()]
    signs = [v > 0 for v in c if v]
    variations = sum(s != t for s, t in zip(signs, signs[1:]))
    if c[-1] > 0 and not variations:
        return ("positive",)
    return ("inspect", int(p.eval(2)), p.intervals(inf=2, eps=sp.Rational(1,1000)))

for r in (7, 8):
    results = []
    for a, b in product(range(3, 7), repeat=2):
        if a+b <= r:
            continue
        h = row(a, b, r, False)
        n = r-1
        g = []
        for k in range(4):
            g.append(h[k]-sum((comb(n-2*j, k-j)*g[j] for j in range(k)), zero))
        assert all(h[k] == sum((comb(n-2*j,k-j)*g[j] for j in range(4)
                                 if 0 <= k-j <= n-2*j), zero) for k in range(r))
        assert g == flag_gamma(a, b, r)
        A, B, C, D = g
        disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
        certs = [root_certificate(p) for p in [*g, disc]]
        results.append((a, b, disc.degree(), all(c == ("positive",) for c in certs),
                        min(int(v) for v in disc.shift(2).all_coeffs())))
        if not results[-1][3]:
            print("EXCEPTION", (a,b,r), certs, "gamma", [p.as_expr() for p in g], flush=True)
        if b == 3 and a+b == r+1:
            print("EXAMPLE", (a,b,r), "symbolic gamma", [p.as_expr() for p in g],
                  "H ascending at 2", [int(p.eval(2)) for p in h],
                  "disc at 2", int(disc.eval(2)), flush=True)
    print("rank", r, "(a,b,disc degree,all five certified positive,min shifted disc coefficient)")
    for record in results:
        print(record)
```
