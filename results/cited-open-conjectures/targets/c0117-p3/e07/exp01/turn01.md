```python
from fractions import Fraction
from itertools import accumulate
from math import factorial

N = 45
fac = [factorial(t) for t in range(N + 1)]
P = [[0] * (t + 1) for t in range(N + 1)]
P[0][0] = 1
edge = [[0] * (t + 1) for t in range(N)]

def parts(t, cap, prefix=()):
    if t == 0:
        yield prefix
    else:
        for k in range(min(t, cap), 0, -1):
            yield from parts(t - k, k, prefix + (k,))

prev = {(): 1}
for t in range(1, N + 1):
    curr = {}
    for shape in parts(t, t):
        k = shape[0]
        below = [0] * k
        hooks = 1
        for width in reversed(shape):
            for j in range(width):
                hooks *= width - j + below[j]
                below[j] += 1
        f, rem = divmod(fac[t], hooks)
        assert rem == 0
        curr[shape] = f
        P[t][k] += f * f
        if len(shape) == 1 or k > shape[1]:
            parent = (k - 1,) + shape[1:] if k > 1 else ()
            edge[t - 1][k - 1] += prev[parent] * f
    assert sum(P[t]) == fac[t]
    prev = curr

A = [list(accumulate(row)) for row in P]
B = [[(t + 1) * A[t][k] - A[t + 1][k] for k in range(t + 1)]
     for t in range(N)]
assert B == edge

def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out

groups = {"small": [], "diagonal": []}
for n in range(14, 45):
    group = groups["small" if n <= 17 else "diagonal"]
    for m in (range(9, n + 1) if n <= 17 else (n,)):
        S = conv(P[m - 1], P[n])
        J = [a - b for a, b in zip(conv(P[m - 1], B[n]), conv(B[m - 1], P[n]))]
        left, right = conv(P[m - 1], P[n + 1]), conv(P[m], P[n])
        for d in range(13, m + n - 15 + 1):
            base = (n - m + 1) * S[d]
            drain = J[d] - J[d - 1]
            assert base > 0 and base - drain == left[d] - right[d]
            group.append((Fraction(drain, base), (m, n, d),
                          left[d], right[d], base, drain))

for name, records in groups.items():
    peak = max(rec[0] for rec in records)
    print(name, "triples", len(records), "distinct pairs", len({r[1][:2] for r in records}),
          "D positive/zero/negative", tuple(sum((r[2] > r[3]) - (r[2] < r[3]) == s
                                               for r in records) for s in (1, 0, -1)),
          "positive drains", sum(r[5] > 0 for r in records))
    print("peak (ratio, triple, left, right, base, drain):",
          [rec for rec in records if rec[0] == peak])
    by_n = [max(r for r in records if r[1][1] == n)
            for n in sorted({r[1][1] for r in records})]
    print("maximizing (m,n,d) by n:", [r[1] for r in by_n])
    print("per-n peaks strictly increasing:", all(a[0] < b[0] for a, b in zip(by_n, by_n[1:])))
    print("minimum D and triple:", min((r[2] - r[3], r[1]) for r in records))
    for ratio, triple, left, right, base, drain in records:
        if ratio > 1:
            print("COUNTEREXAMPLE", triple, left, right, left - right)
```
