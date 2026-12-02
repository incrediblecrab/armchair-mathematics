```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from math import comb, lcm, prod

n = 5

def partitions(d, slots, cap):
    if slots == 0:
        if d == 0:
            yield ()
        return
    for k in range(min(d, cap), -1, -1):
        for tail in partitions(d-k, slots-1, k):
            yield (k,) + tail

@cache
def orbit(r):
    return frozenset(permutations(r))

@cache
def squeezes(r):
    # Off-diagonal coefficients of the Jack operator on m_r, divided by tau.
    # Count contributions to just the decreasing representative of each orbit.
    out = Counter()
    for e in orbit(r):
        for i in range(n):
            for j in range(i+1, n):
                h = e[i] - e[j]
                for k in range(1, h):
                    v = list(e)
                    v[i] -= k
                    v[j] += k
                    if v == sorted(v, reverse=True):
                        out[tuple(v)] += h
    return out

def normalized_jack(shape, t, parts):
    def eigen(r):
        return sum(k*(k-1)//2 + t*(n-i-1)*k for i, k in enumerate(r))

    top = eigen(shape)
    rhs = defaultdict(Q)
    coeff = {}
    for r in parts:  # descending lex order extends dominance
        if r == shape:
            c = Q(1)
        elif rhs[r]:
            c = rhs[r] / (top - eigen(r))
        else:
            continue
        coeff[r] = c
        for s, weight in squeezes(r).items():
            rhs[s] += t * weight * c

    at_one = sum(c * len(orbit(r)) for r, c in coeff.items())
    # Independent principal specialization from the proof of Proposition 3.12.
    hook_value = prod(
        (j + (n-i)*t) /
        (row-1-j + (1 + sum(z > j for z in shape[i+1:]))*t)
        for i, row in enumerate(shape) for j in range(row)
    )
    assert at_one == hook_value
    return {r: c / at_one for r, c in coeff.items()}

def gap_substitution(poly):
    # In this order the four shears give x_i = y_i + ... + y_5.
    for i in range(n-1):
        out = defaultdict(int)
        for e, v in poly.items():
            for k in range(e[i]+1):
                u = list(e)
                u[i] -= k
                u[i+1] += k
                out[tuple(u)] += comb(e[i], k) * v
        poly = out
    return poly

for a in (3, 4, 5):
    lam, mu = (a, 3, 2, 1, 0), (a, 2, 2, 2, 0)
    d = sum(lam)
    parts = list(partitions(d, n, d))
    for t in (Q(1, 3), Q(3, 2), Q(5, 2)):
        L = normalized_jack(lam, t, parts)
        M = normalized_jack(mu, t, parts)
        diff = {r: L.get(r, 0) - M.get(r, 0) for r in L.keys() | M.keys()}
        den = lcm(*(c.denominator for c in diff.values()))
        x = {e: int(c*den) for r, c in diff.items() if c for e in orbit(r)}
        y = gap_substitution(x)

        assert sum(y.values()) == sum(
            v * prod((n-i)**k for i, k in enumerate(e)) for e, v in x.items()
        )
        assert all(v == 0 for e, v in y.items() if sum(e[:-1]) < 2)
        neg = [(v, e) for e, v in y.items() if v < 0]
        pos = [(v, e) for e, v in y.items() if v > 0]
        total = comb(d+n-1, n-1)
        print(f"a={a} tau={t} degree={d} positive={len(pos)} "
              f"zero={total-len(pos)-len(neg)} negative={len(neg)}")
        v, e = min(neg or pos)
        print("  " + ("most negative" if neg else "smallest positive"),
              "gap exponent =", e, "coefficient =", Q(v, den))
```
