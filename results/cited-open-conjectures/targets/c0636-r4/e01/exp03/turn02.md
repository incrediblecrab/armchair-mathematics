```python
from fractions import Fraction
from itertools import accumulate
from math import pi, sqrt
from operator import sub
from time import monotonic

def center(g, m):
    a, b = 2*m - 1, 3*m - 1
    t = (5*m*m - 5*m + 4)//2
    pos = neg = 0
    for u in range(t, -1, -a):
        for s in range(u, -1, -b):
            v = g[s]
            if s >= 1:
                v -= 2*g[s-1]
            if s >= 2:
                v += g[s-2]
            if v < 0:
                neg += v
            else:
                pos += v
    return t, g[t] - 2*g[t-1] + g[t-2], pos, neg

start = monotonic()
g = [1]
rows = []
for m in range(500):
    # Extend G_m to the precision needed for G_{m+1} by reciprocity.
    degree = 5*m*m
    end = 5*(m+1)**2//2
    g.extend([g[degree-s] if s <= degree else 0
              for s in range(len(g), end+1)])

    # G_{m+1}/G_m from the three q-factorials in the Gaussian binomial.
    for h, d in zip(range(6*m+1, 6*m+7), (m+1, *range(5*m+1, 5*m+6))):
        if h <= end:
            g[h:] = map(sub, g[h:], g[:-h])
        for r in range(min(d, end+1)):
            g[r::d] = accumulate(g[r::d])

    M = m+1
    if M % 5:
        continue
    n = M//5
    t, raw, pos, neg = center(g, M)
    c = pos + neg
    scaled = Fraction(c*M**4 * 5**(5*M), 6**(6*M))
    rows.append((n, scaled, raw, c))
    if n in (1, 2, 4):
        assert c == {1: 27, 2: 1085390, 4: 36053905658759562}[n]
    if n in (1, 2, 60, 61, 64, 80, 96, 100) or c <= 0:
        print(f"n={n} t={t} center={c} ratio_to_prediction="
              f"{float(scaled)*30*pi/sqrt(3):.10f}", flush=True)
    if c < 0 or monotonic()-start > 240:
        break

gap = [r for r in rows if r[0] >= 61]
print("consecutive_n=1..", rows[-1][0], sep="")
print("nonpositive_centers:", [n for n, _, _, c in rows if c <= 0])
print("nonnegative_unshifted_second_differences_in_gap:",
      [n for n, _, raw, _ in gap if raw >= 0])
print("scaled_center_fails_to_decrease_at:",
      [v[0] for u, v in zip(rows, rows[1:]) if v[1] >= u[1]])
print(f"last_n={n} t={t} raw={raw}\npositive_sum={pos}\nnegative_sum={neg}\ncenter={c}")
print(f"elapsed={monotonic()-start:.1f}s")
```
