```python
from fractions import Fraction as F
from collections import Counter
from math import gcd, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(1, min(n, cap) + 1):
        for tail in partitions(n - j, j):
            yield (j,) + tail

def primary(n, q, e):
    all_parts, no_ones = [], []
    for m in range(n // e + 1):
        total = allowed = F(0)
        for p in partitions(m, m):
            col_squares = sum(min(a, b) for a in p for b in p)
            w = F(1, q ** (e * col_squares))
            for mult in Counter(p).values():
                for k in range(1, mult + 1):
                    w /= 1 - F(1, (-q) ** (e * k))
            total += w
            if 1 not in p:
                allowed += w
        all_parts.append(total)
        no_ones.append(allowed)
    return all_parts, no_ones

def log_derivative(a):
    # Coefficients of t A'(t)/A(t), with A(0)=1.
    v = [F(0)]
    for k in range(1, len(a)):
        v.append(k * a[k] - sum(v[j] * a[k-j] for j in range(1, k)))
    return v

def filtered(n, q):
    h = q + 1
    a, r = primary(n, q, 1)
    c = [h * (x-y) for x, y in zip(log_derivative(r), log_derivative(a))]
    terms = {}
    for d in range(1, gcd(n, h) + 1):
        if gcd(n, h) % d:
            continue
        v = [F(1)]
        for k in range(1, n + 1):
            v.append(sum((c[j] * v[k-j] for j in range(d, k+1, d)), F(0)) / k)
        phi = sum(gcd(i, d) == 1 for i in range(1, d+1))
        terms[d] = sum(v) if d == 1 else phi * v[n]
    return terms

def direct_classes(n, q):
    # Track dimension and determinant exponent mod h without a character filter.
    h = q + 1
    dp = [[F(0)] * h for _ in range(n+1)]
    dp[0][0] = F(1)
    for e in range(1, n+1):
        s = (-q)**e
        M = abs(1-s)
        a, r = primary(n, q, e)
        weights = r if e == 1 else a
        seen = set()
        for x in range(M):
            if x in seen:
                continue
            y, length = x, 0
            while y not in seen:
                seen.add(y)
                length += 1
                y = (-q*y) % M
            if length != e:
                continue
            # Product of the eigenvalues in this orbit is zeta_h^det.
            det = x if s < 0 else -x
            for i in range(n-e, -1, -1):
                for m in range(1, (n-i)//e + 1):
                    for j, mass in enumerate(dp[i]):
                        if mass and weights[m]:
                            dp[i+e*m][(j+det*m) % h] += mass * weights[m]
    return h * dp[n][0]

checks = {(5, 2): F(5593, 12672), (6, 2): F(1764737, 3870720),
          (3, 5): F(71, 175)}
for n, q in [*checks, (4, 7), (9, 2)]:
    terms = filtered(n, q)
    delta = sum(terms.values())
    assert delta == direct_classes(n, q)
    if (n, q) in checks:
        assert delta == checks[n, q]
        print("check", (n, q), delta)
        continue
    order = (q**(n*(n-1)//2) * prod(q**i - (-1)**i for i in range(2, n+1))
             // gcd(n, q+1))
    degree = q**(n-1) * (q**n - (-1)**n) // (q+1)
    assert (delta * order).denominator == 1
    print("target", (n, q), "degree", degree, "PSU order", order,
          "derangements", delta * order, "delta", delta, "gap", delta - F(89, 325))
    print("contributions by character order:", {d: str(v) for d, v in terms.items()})
```
