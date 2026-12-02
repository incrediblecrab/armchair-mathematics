```python
from fractions import Fraction
from functools import cache
from math import comb, factorial
from tempfile import NamedTemporaryFile
import json

@cache
def paths(dx, dy):
    return comb(dx + dy, dx) if dx >= 0 and dy >= 0 else 0

def det(rows):
    a = [row[:] for row in rows]
    sign = prev = 1
    for k in range(len(a) - 1):
        p = next((i for i in range(k, len(a)) if a[i][k]), None)
        if p is None:
            return 0
        if p != k:
            a[k], a[p] = a[p], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j] = (pivot*a[i][j] - a[i][k]*a[k][j]) // prev
        prev = pivot
    return sign*a[-1][-1]

def evaluations(lam, mu, n):
    left = [i + m for i, m in enumerate(mu, 1)]
    left[-1] = 4  # Q includes y=(5,4).
    right = [i + a - 1 for i, a in enumerate(lam, 1)]
    A = [(l - 1 - i, i) for i, l in enumerate(left, 1)]
    P, Q = [0], [0]
    for t in range(1, n + 3):  # Q has degree n+1; hold out n+2.
        B = [(r - j, t + j - 1) for j, r in enumerate(right, 1)]
        def row(x, h):
            return [paths(bx - x, by - h) for bx, by in B]
        M = [row(*a) for a in A]
        Q.append(det(M))
        pinned = 0
        for u in range(1, t + 1):
            v = row(-1, u + 4)
            fourth = [a - b for a, b in zip(M[3], v)]
            pinned += det(M[:3] + [fourth, row(0, u + 4)])
        P.append(pinned)
    return P, Q

def two_label_count(lo, hi, strict):
    # The cells with the smaller label, together with the inner diagram,
    # form an intermediate partition. A zero part can only be followed by zero.
    @cache
    def count(i, previous):
        if i == len(hi):
            return 1
        limit = min(hi[i], max(0, previous - int(strict)))
        return sum(count(i + 1, a) for a in range(lo[i], limit + 1))
    return count(0, hi[0] + 1)

def interpolate(values, d):
    assert values[:2] == [0, 1]
    diffs = values[:]
    c = []
    while diffs:
        c.append(diffs[0])
        diffs = [b - a for a, b in zip(diffs, diffs[1:])]
    assert all(x > 0 for x in c[1:d+1]) and not any(c[d+1:])
    c = c[:d+1]
    L = sum(Fraction((-1)**(k-1)*c[k], k) for k in range(1, d+1))
    # Independent extraction of the slope by Lagrange weights on 0,...,d.
    assert L == sum(Fraction((-1)**(j-1)*comb(d, j)*values[j], j)
                    for j in range(1, d+1))
    den = factorial(d)
    power = [0]*(d+1)
    falling = [1]
    for k in range(d+1):
        scale = c[k]*(den // factorial(k))
        for j, a in enumerate(falling):
            power[j] += scale*a
        falling = ([0] + falling)
        for j in range(len(falling)-1):
            falling[j] -= k*falling[j+1]
    assert Fraction(power[1], den) == L and sum(power) == den
    return L, power, c

records, margins = [], []
positive = zero = negative = 0
print("s e |P| Omega_P(2) [t]P [t]Q [t](Q-P)/[t]Q", flush=True)
for s in (4, 8, 12, 16):
    for e in (-2, 0, 2):
        lam = (3*s+8, 2*s+6, 2*s+1, s+3, s)
        mu = (2*s+2+e, s+1, 2, 0, 0)
        n = sum(lam) - sum(mu)
        P, Q = evaluations(lam, mu, n)
        assert P[2] == two_label_count(mu, lam, True)
        outer = tuple(a+i for i, a in enumerate(lam))
        inner = tuple(a+i for i, a in enumerate(mu[:4])) + (3,)
        assert Q[2] == two_label_count(inner, outer, False)
        assert all(p <= q for p, q in zip(P, Q))
        lp, power, c = interpolate(P, n)
        lq, _, _ = interpolate(Q, n+1)
        assert lq > 0
        ratio = (lq - lp)/lq
        margins.append((s, e, lp, ratio))
        print(s, e, n, P[2], lp, lq, ratio, flush=True)
        positive += sum(x > 0 for x in power[1:])
        zero += sum(x == 0 for x in power[1:])
        negative += sum(x < 0 for x in power[1:])
        records.append(dict(s=s, e=e, lam=lam, mu=mu[:3], P=P, Q=Q, c=c))
        for j, x in enumerate(power):
            if x < 0:
                print("CANDIDATE", lam, mu[:3], "degree", j,
                      "coefficient", Fraction(x, factorial(n)), "c =", c, flush=True)

with NamedTemporaryFile(mode="w", prefix="one-cell-evaluations-", suffix=".json",
                        dir=".", delete=False) as out:
    json.dump(records, out)
    print("Saved integer evaluations and strict-chain counts:", out.name)
print("Positive-degree P coefficients (positive, zero, negative):", positive, zero, negative)
s, e, lp, ratio = min(margins, key=lambda a: a[2])
print("Smallest [t]P:", s, e, lp)
s, e, lp, ratio = max(margins, key=lambda a: a[3])
print("Largest [t](Q-P)/[t]Q:", s, e, ratio)
```
