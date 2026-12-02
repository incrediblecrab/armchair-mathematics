```python
from collections import defaultdict
from functools import cache
from itertools import product, permutations
from math import prod
from sympy import Poly, ZZ, cyclotomic_poly, symbols

# Integer polynomials in ascending degree; () denotes zero.
def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for j, v in enumerate(b):
        c[j] += v
    return trim(c)

def mul(a, b):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[i+j] += u*v
    return trim(c)

def times(polys):
    a = (1,)
    for b in polys:
        a = mul(a, b)
    return a

@cache
def gaussian(n, r):
    if not 0 <= r <= n:
        return ()
    if r == 0 or r == n:
        return (1,)
    return add(gaussian(n-1, r-1), (0,)*r + gaussian(n-1, r))

def kernel(k):
    z = (0,)*4
    old, deg = {z: [1]}, 0
    for i, j in permutations(range(4), 2):
        for h in range(k):
            deg += h
            new = {v: p + [0]*h for v, p in old.items()}
            for v, p in old.items():
                w = list(v)
                w[i] += 1
                w[j] -= 1
                w = tuple(w)
                if w not in new:
                    new[w] = [0]*(deg+1)
                a = new[w]
                for d, c in enumerate(p):
                    a[d+h] -= c
            old = new
    return {v: trim(p) for v, p in old.items() if any(p)}

@cache
def branches(eta):
    by_increment = defaultdict(list)
    for theta in product(*(range(b, a+1) for a, b in zip(eta, eta[1:]))):
        wt = times(gaussian(a-b, a-c) for a, b, c in zip(eta, eta[1:], theta))
        by_increment[sum(eta)-sum(theta)].append((theta, wt))
    return by_increment

@cache
def whittaker(eta, beta):
    if sum(eta) != sum(beta):
        return ()
    if len(eta) == 1:
        return (1,)
    p = ()
    for theta, wt in branches(eta).get(beta[-1], ()):
        p = add(p, mul(wt, whittaker(theta, beta[:-1])))
    return p

def exact_div(a, b):
    assert b and len(a) >= len(b)
    r = list(a)
    q = [0]*(len(a)-len(b)+1)
    for d in reversed(range(len(q))):
        q[d], rem = divmod(r[d+len(b)-1], b[-1])
        assert rem == 0, ("nonintegral quotient", d, rem)
        for j, c in enumerate(b):
            r[d+j] -= q[d]*c
    assert not any(r) and mul(q, b) == a
    return trim(q)

t = symbols("t")
def poly(a):
    return Poly.from_list(list(reversed(a)), t, domain=ZZ)

cyclo = {Poly(cyclotomic_poly(j, t), t, domain=ZZ): j for j in range(1, 81)}
def factors(p):
    scale, fs = p.factor_list()
    out = []
    for f, m in fs:
        if f == Poly(t, t, domain=ZZ):
            label = "t"
        elif f in cyclo:
            label = f"Phi{cyclo[f]}"
        else:
            label = tuple(reversed(f.all_coeffs()))
        out.append((label, m))
    return scale, out

for k in (2, 3):
    D = kernel(k)
    den = D[(0,)*4]
    check = times(gaussian(r*k-1, k-1) for r in range(1, 5))
    assert den == tuple(24*c for c in check)
    for s in (4, 5, 6):
        eta = (2*s, s+1, s-1, 0)
        num = ()
        for v, p in D.items():
            if v != tuple(sorted(v)):
                continue
            beta = tuple(s-i for i in v)
            if beta[-1] < 0 or beta[0] > eta[0]:
                continue
            orbit = set(permutations(v))
            assert all(D.get(w) == p for w in orbit)
            w = whittaker(eta, beta)
            num = add(num, tuple(len(orbit)*c for c in mul(p, w)))
        F = times((1,)*(k*a+l+1) for a in range(4) for l in range(s))
        A = exact_div(mul(F, num), den)
        lo = next(i for i, c in enumerate(A) if c)
        neg = [(i, c) for i, c in enumerate(A) if c < 0]
        print("s,k", (s,k), "support ends", (lo,len(A)-1),
              "interior zeros", A[lo:].count(0), "negative terms", neg,
              "edge coefficients (ascending)", A[lo:lo+4], A[-4:],
              "A(1)", sum(A), flush=True)
        n, d = poly(num), poly(den)
        g = n.gcd(d)
        print("exact A/F numerator factors", factors(n.exquo(g)),
              "denominator factors", factors(d.exquo(g)), flush=True)
```
