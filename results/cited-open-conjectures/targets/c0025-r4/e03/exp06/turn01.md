```python
from fractions import Fraction as Q
from collections import Counter
from math import gcd, prod

N = 9
target = Q(89, 325)

def partitions(n, largest):
    if n == 0:
        yield ()
    for j in range(min(n, largest), 0, -1):
        for rest in partitions(n - j, j):
            yield (j,) + rest

A = [Q(0) for _ in range(N + 1)]
B_iso = A.copy()
B_non = A.copy()
for n in range(N + 1):
    for p in partitions(n, n):
        m = Counter(p)
        exponent = sum(sum(j >= i for j in p)**2 for i in range(1, n + 1))
        c = 2**exponent * prod(1 - Q(1, (-2)**k)
                               for v in m.values() for k in range(1, v + 1))
        w = Q(1) / c
        A[n] += w
        if n <= 1:
            B_iso[n] += w
        if m[1] == 0:
            B_non[n] += w

assert B_iso[:2] == [1, Q(1, 3)] and not any(B_iso[2:])

def proportions(B):
    # r = B/A modulo x^(N+1), with A[0] = 1.
    r = []
    for n in range(N + 1):
        r.append(B[n] - sum(A[k] * r[n-k] for k in range(1, n+1)))

    # f[n][e] tracks x^n t^e, with determinant exponent e modulo 3.
    f = [[Q(1), Q(0), Q(0)]] + [[Q(1, 3)] * 3 for _ in range(N)]
    for j in range(3):
        h = [[Q(0)] * 3 for _ in range(N + 1)]
        for n in range(N + 1):
            for k in range(n + 1):
                for e in range(3):
                    h[n][(e + j*k) % 3] += f[n-k][e] * r[k]
        f = h
    return [3 * row[0] for row in f]

assert proportions(A)[1:] == [1] * N
seeds = {("isotropic", 6): Q(4453, 10395),
         ("nonsingular", 5): Q(5593, 12672),
         ("nonsingular", 6): Q(1764737, 3870720)}

for action, B, dims in [("isotropic", B_iso, (6, 9)),
                        ("nonsingular", B_non, (5, 6, 7, 9))]:
    delta = proportions(B)
    for d in dims:
        order = (2**(d*(d-1)//2) * prod(2**i - (-1)**i for i in range(2, d+1))
                 // gcd(3, d))
        ns = 2**(d-1) * (2**d - (-1)**d) // 3
        degree = ns if action == "nonsingular" else (4**d - 1)//3 - ns
        D = delta[d] * order
        assert D.denominator == 1 and 0 <= D <= order
        if (action, d) in seeds:
            assert delta[d] == seeds[action, d]
        print(action, "d =", d, "degree =", degree, "|PSU| =", order,
              "D =", D, "delta =", delta[d], "delta - target =", delta[d] - target,
              "325D - 89|PSU| =", 325*D - 89*order)
```
