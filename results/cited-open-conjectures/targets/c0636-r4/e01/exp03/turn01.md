```python
from fractions import Fraction
from itertools import accumulate
from math import pi, sqrt
from operator import sub
from time import monotonic

def test_center(n):
    m = 5*n
    a, b = 2*m - 1, 3*m - 1
    t = (5*m*m - 5*m + 4)//2
    g = [1] + [0]*t

    # After step j the product is [5m+j choose j]_q, of degree 5mj.
    for j in range(1, m + 1):
        end = min(t, 5*m*j) + 1
        h = 5*m + j
        if h < end:
            g[h:end] = map(sub, g[h:end], g[:end-h])
        for r in range(j):
            g[r:end:j] = accumulate(g[r:end:j])

    # In descending order the two lower entries still have their original values.
    for s in range(t, 1, -1):
        g[s] += g[s-2] - 2*g[s-1]
    g[1] -= 2*g[0]
    raw = g[t]

    # Sum every shifted second difference, keeping both signs separately.
    pos = neg = 0
    for u in range(t, -1, -a):
        for s in range(u, -1, -b):
            v = g[s]
            if v < 0:
                neg += v
            else:
                pos += v

    # Independent extraction from the same numerator by formal series division.
    for h in (a, b):
        for r in range(h):
            g[r::h] = accumulate(g[r::h])
    c = g[t]
    assert c == pos + neg
    scaled = Fraction(c*m**4 * 5**(5*m), 6**(6*m))
    ratio = float(scaled) * (30*pi/sqrt(3))
    print(f"n={n} t={t} center={c} ratio_to_prediction={ratio:.10f}", flush=True)
    if n in (2, 61) or c <= 0:
        print(f"  raw={raw}\n  positive_sum={pos}\n  negative_sum={neg}", flush=True)

start = monotonic()
for n in (1, 2, 4, 8, 16, 32, 61, 64):
    test_center(n)
print(f"elapsed={monotonic()-start:.1f}s", flush=True)
```
