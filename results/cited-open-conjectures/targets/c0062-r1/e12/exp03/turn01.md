```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod
import numpy as np

def nprime(shape):
    return sum(w * (w - 1) // 2 for w in shape)

def branch(lam, rho, k):
    # Exponents of (1-t^d) in (c_lambda/c_rho)*psi_{lambda/rho}.
    # In changed rows outside changed columns, psi replaces c by c'.
    cols = {c for L, R in zip(lam, rho) for c in range(R + 1, L + 1)}
    E = Counter()
    for i, (L, R) in enumerate(zip(lam, rho)):
        for c in range(1, L + 1):
            prime = L != R and c not in cols
            def exponent(shape):
                arm = shape[i] - c
                leg = sum(w >= c for w in shape[i + 1:])
                return k * (arm + int(prime)) + leg + int(not prime)
            E[exponent(lam)] += 1
            if c <= R:
                E[exponent(rho)] -= 1
    assert sum(E.values()) == sum(lam) - sum(rho)
    return {d: m for d, m in E.items() if m}

def times_binomial(v, d):
    w = np.zeros(len(v) + d, dtype=object)
    w[:len(v)] = v
    w[d:] -= v
    return w

def run(s, k):
    lam = (3*s, 3*s, 2*s, s)
    n, a, b = sum(lam), 2*s, 7*s
    terms = []
    checksum = tail_at_two = Fraction(0)
    for i, j, l in product(range(s + 1), repeat=3):
        rho = (3*s, 3*s-i, 2*s-j, s-l)
        r, shift = i+j+l, k*nprime(rho)
        E = branch(lam, rho, k)
        value = Fraction(
            (1 << shift) * prod((1-(1 << d))**m for d, m in E.items() if m > 0),
            prod((1-(1 << d))**(-m) for d, m in E.items() if m < 0))
        checksum += (-1)**r * value
        if r >= a:
            sign = (-1)**(r-a)
            tail_at_two += sign * value
            terms.append((shift, sign, E))
    assert checksum == 1 << (n + k*nprime(lam))
    assert len(terms) == comb(s+3, 3)

    keys = sorted(set().union(*(E for _, _, E in terms)))
    common = Counter({d: min(E.get(d, 0) for _, _, E in terms) for d in keys})
    polys = []
    for shift, sign, E in terms:
        v = np.array([sign], dtype=object)
        for d in keys:
            for _ in range(E.get(d, 0) - common[d]):
                v = times_binomial(v, d)
        polys.append((shift, v))
    total = np.zeros(max(h + len(v) for h, v in polys), dtype=object)
    for h, v in polys:
        total[h:h+len(v)] += v

    common.update(range(1, b+1))  # retain (t;t)_b
    common[1] -= n                # divide by (1-t)^n
    for d, m in sorted(common.items()):
        for _ in range(max(0, m)):
            total = times_binomial(total, d)
    p = total.tolist()
    while p and not p[-1]:
        p.pop()
    assert p
    for d, m in sorted(common.items()):
        for _ in range(max(0, -m)):
            for h in range(d, len(p)):
                p[h] += p[h-d]
            assert len(p) > d and not any(p[-d:]), ("inexact division", s, k, d)
            del p[-d:]

    at_two = 0
    for x in reversed(p):
        at_two = 2*at_two + x
    assert at_two == (-1)**n * prod(1-(1 << d) for d in range(1, b+1)) * tail_at_two
    lo = next(h for h, x in enumerate(p) if x)
    hi = len(p)-1
    mid = (lo+hi)//2
    neg = [(h, x) for h, x in enumerate(p) if x < 0]
    print(f"s={s} k={k} terms={len(terms)} support={lo}..{hi}"
          f" positive={sum(x > 0 for x in p)} gaps={p[lo:].count(0)}"
          f" negative={len(neg)} endpoints={(p[lo],p[hi])}"
          f" coeff[{mid}]={p[mid]} first_negative={neg[:1]}", flush=True)

for s, k in product((4, 6, 8), (2, 3, 5)):
    run(s, k)
```
