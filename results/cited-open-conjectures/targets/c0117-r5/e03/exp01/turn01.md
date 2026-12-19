```python
from fractions import Fraction
from math import factorial, perm, prod

grid = [(h, m, m + gap)
        for h in (16, 20, 24, 28, 32)
        for m in (h*h//2, h*h, 2*h*h)
        for gap in (0, 1)]
cap = {}
for h, m, n in grid:
    for s in (m-1, m, n, n+1):
        cap[s] = max(h, cap.get(s, 0))
assert all(s >= 2*h for s, h in cap.items())

def partitions(t, bound):
    if t == 0:
        yield ()
    else:
        for a in range(min(t, bound), 0, -1):
            for tail in partitions(t-a, a):
                yield (a,) + tail

B = {s: [0]*(h+1) for s, h in cap.items()}
for t in range(max(cap.values())+1):
    tails = []
    ft = factorial(t)
    square_sum = 0
    for mu in partitions(t, t):
        heights = [sum(a >= j for a in mu) for j in range(1, max(mu, default=0)+1)]
        hooks = prod(a-j + heights[j-1]-i + 1
                     for i, a in enumerate(mu, 1) for j in range(1, a+1))
        fmu, rem = divmod(ft, hooks)
        assert rem == 0
        square_sum += fmu*fmu
        tails.append((hooks, tuple(i-t-a for i, a in enumerate(mu, 1))))
    assert square_sum == ft

    for s in cap:
        if t > cap[s]:
            continue
        falling = [perm(s, t-ell) for ell in range(t+1)]
        total = 0
        for hooks, offsets in tails:
            f, rem = divmod(falling[len(offsets)] * prod(s+c for c in offsets), hooks)
            assert rem == 0 and f > 0
            total += f*f
        B[s][t] = total

for s, row in B.items():
    assert row[:3] == [1, (s-1)**2,
                       (s*(s-3)//2)**2 + ((s-1)*(s-2)//2)**2]

def coefficient(a, b, h):
    return sum(B[a][t]*B[b][h-t] for t in range(h+1))

results = []
print("h m n d floor(10^12*ratio) D R")
for h, m, n in grid:
    d = m+n-h
    R = coefficient(m, n, h)
    D = coefficient(m-1, n+1, h) - R
    ratio = Fraction(m*m*D, (n-m+1)*h*R)
    results.append((ratio, h, m, n, d))
    print(h, m, n, d, (10**12 * ratio).__floor__(), D, R)
print("negative zero positive:", *(sum((r > 0)-(r < 0) == sign
                                      for r, *_ in results) for sign in (-1, 0, 1)))
for name, entry in (("minimum", min(results)), ("maximum", max(results))):
    ratio, h, m, n, d = entry
    print(name, "at (h,m,n,d) =", (h, m, n, d), "exact ratio =", ratio)
```
