```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import sympy as sp

x = sp.Symbol("x")
start = monotonic()

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k*S(n-1, k) + S(n-1, k-1)

@cache
def assignments(n, ell, u):
    # Maps to ell+u labeled boxes, hitting every one of the last u.
    return sum((-1)**h * comb(u, h) * (ell+u-h)**n for h in range(u+1))

@cache
def blocks(A, B, c):
    counts = [0]*(c+min(A, B)+1)
    for ell in range(c+1):
        ways = S(c, ell)
        if not ways:
            continue
        for u in range(min(A, B)+1):
            # ell blocks anchored by a clique partition, u unanchored mixed blocks.
            z = assignments(A, ell, u)*assignments(B, ell, u)
            v, rem = divmod(z, factorial(u))
            assert rem == 0
            counts[ell+u] += ways*v
    return tuple((k, v) for k, v in enumerate(counts) if v)

def canon(a, b, c):
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a, b), max(a, b), c

@cache
def H(a, b, c):
    s = a+b+c
    if s == 1:
        return (1,)
    diff = [0]*(s+1)
    for i in range(a+1):
        for j in range(b+1):
            choices = comb(a, i)*comb(b, j)
            for k, v in blocks(a-i, b-j, c):
                d = s-i-j-k
                if d == 0:
                    continue
                w = choices*v*(1 if d%2 else -1)
                for t, z in enumerate(H(*canon(i, j, k))):
                    value = w*z
                    diff[t] += value
                    diff[t+d+1] -= value
    h = list(accumulate(diff[:s]))
    h[-1] += (-1)**(s-1)
    assert h.pop() == 0
    assert h == h[::-1] and min(h) > 0
    return tuple(h)

def gamma(h):
    d = len(h)-1
    residual = list(h)
    g = []
    for k in range(d//2+1):
        v = residual[k]
        g.append(v)
        for t in range(d-2*k+1):
            residual[t+k] -= v*comb(d-2*k, t)
    assert not any(residual)
    return tuple(g)

def poly(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), x, domain=sp.ZZ)

def variations(signs):
    signs = [z for z in signs if z]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_certificate(h):
    P = poly(h)
    Q = P.exquo(P.gcd(P.diff())).primitive()[1]
    a, b = Q, Q.diff()
    chain = [a]
    while not b.is_zero:
        chain.append(b)
        r = -a.prem(b)
        if b.LC() < 0 and (a.degree()-b.degree()+1)%2:
            r = -r
        a, b = b, r.primitive()[1]
    return (Q.degree(),
            variations([sp.sign(f.LC())*(-1)**f.degree() for f in chain]),
            variations([sp.sign(f.TC()) for f in chain]))

h33 = H(3, 3, 0)
g33 = gamma(h33)
print("control K33: H ascending", h33, "gamma ascending", g33,
      "gamma discriminant", poly(g33).discriminant(), flush=True)
assert g33 == (31, 357, 175) and poly(g33).discriminant() == 105749

total = 0
for p in range(2, 17):
    qmax = 64 if p <= 4 else 40 if p <= 8 else 32-p
    simple = 0
    for q in range(p, qmax+1):
        h = H(p, q, 0)
        # Independent check: signed linear coefficient of the chromatic polynomial.
        mu_abs = sum((-1)**(p+k)*S(p, k)*factorial(k-1)*k**q
                     for k in range(1, p+1))
        assert h[0] == mu_abs and len(h)-1 == p+q-2
        g = gamma(h)
        assert min(g) > 0
        intervals = poly(g).intervals(sup=0)
        negative = sum(m for _, m in intervals)
        if negative != len(g)-1:
            print("CANDIDATE", p, q, "H ascending", h, "gamma ascending", g,
                  "squarefree H (degree,V(-inf),V(0))", sturm_certificate(h),
                  flush=True)
            raise SystemExit
        simple += int(len(intervals) == len(g)-1)
        total += 1
        if (p, q) in {(2, 6), (4, 4), (6, 6)}:
            print("sample", (p, q), "gamma ascending", g, flush=True)
    print("p", p, "q", (p, qmax), "all certified;", simple,
          "with simple gamma roots; elapsed", round(monotonic()-start, 2),
          flush=True)
print("TOTAL", total, "quotient states", H.cache_info().currsize, flush=True)
```
