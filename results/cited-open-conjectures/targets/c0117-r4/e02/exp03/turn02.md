```python
from fractions import Fraction
from math import factorial, isqrt, perm, prod

cases = [(d, m, d + 2*m*(1 + isqrt(d-1)))
         for d in range(20, 33) for m in (d//2, 3*d//4)]
R = max(hi + 2*d + 1 for d, m, hi in cases)

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for rest in partitions(s-a, a):
            yield (a,) + rest

def difference_edges(values):
    left, right = [], []
    while values:
        left.append(values[0])
        right.append(values[-1])
        values = [b-a for a, b in zip(values, values[1:])]
    return left, right

short, H = [], []
for j in range(33):
    grid = range(2*j, 4*j+1)
    samples = [0]*len(grid)
    row = [0]*(j+1)
    falling = [[perm(r, e) for r in grid] for e in range(j+1)]
    for mu in partitions(j, j):
        hooks = prod(a-c+1+sum(b >= c for b in mu[i+1:])
                     for i, a in enumerate(mu) for c in range(1, a+1))
        f = factorial(j)//hooks
        row[j-(mu[0] if mu else 0)] += f*f
        offsets = [j+a-i for i, a in enumerate(mu, 1)]
        fall = falling[j-len(mu)]
        for q, r in enumerate(grid):
            dim, rem = divmod(fall[q]*prod(r-c for c in offsets), hooks)
            assert rem == 0
            samples[q] += dim*dim
    assert sum(row) == factorial(j)
    short.append(row)
    _, edge = difference_edges(samples)
    assert edge[-1] == factorial(2*j)//factorial(j)
    h = [None]*(2*j) + samples
    while len(h) <= R:
        for i in range(len(edge)-2, -1, -1):
            edge[i] += edge[i+1]
        h.append(edge[0])
    H.append(h)

def F(d, m, n):
    return (sum(c*H[d-i][n+1] for i, c in enumerate(short[m-1]))
            - sum(c*H[d-i][n] for i, c in enumerate(short[m])))

def newton(d, m, base):
    left, _ = difference_edges([F(d, m, n)
                                for n in range(base, base+2*d+1)])
    assert left[-1] == 0
    assert left[-2] == factorial(2*d)//factorial(d)
    return left[:-1]

# Certify the unbounded continuation of the same 26 scans.
good = positive = zero = negative = 0
fallback = []
layer_gains = []
for d, m, hi in cases:
    c = newton(d, m, 2*d)
    positive += sum(x > 0 for x in c)
    zero += c.count(0)
    negative += sum(x < 0 for x in c)
    if min(c) >= 0 and c[0] > 0:
        good += 1
    else:
        z = newton(d, m, hi)
        fallback.append((d, m, hi, min(z) >= 0 and z[0] > 0))

    def gap(n):
        return H[d][n] - (m-1)**2 * H[d-1][n]

    for n in range(2*d, hi):
        if gap(n)*gap(n+1) < 0:
            for r in (n, n+1):
                T1 = (m-1)**2 * H[d-1][r]
                S1 = (m-2)**2 * H[d-1][r+1]
                layer_gains.append((Fraction(S1-T1, T1), d, m, r))

print("Stable-domain certificates at base 2d:", good, "of", len(cases))
print("Newton coefficients there: positive, zero, negative =", positive, zero, negative)
print("Fallback certificates at scan end, if needed:", fallback)
print("Deficit-one layer grows at crossover endpoints:",
      sum(x > 0 for x, *_ in layer_gains), "of", len(layer_gains))
for label, select in (("minimum", min), ("maximum", max)):
    gain, d, m, n = select(layer_gains)
    print(label, "relative deficit-one gain at (d,m,n) =", (d,m,n),
          "floor ppm =", 10**6*gain.numerator//gain.denominator, "exact =", gain)
```
