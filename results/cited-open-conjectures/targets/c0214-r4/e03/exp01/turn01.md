```python
from itertools import product
from fractions import Fraction
from math import factorial
import numpy as np

def strict_chains(N, r, mu):
    lo = mu + (0,) * (r - len(mu))
    lam = tuple(range(N, N - r, -1))
    hi = lam[:-1] + (lam[-1] - 1,)  # omit the unique maximum (r,N)
    states = []

    def visit(prefix, cap):
        i = len(prefix)
        if i == r:
            states.append(prefix)
            return
        for x in range(lo[i], min(cap, hi[i]) + 1):
            visit(prefix + (x,), max(0, x - 1))

    visit((), N)
    idx = {s: j for j, s in enumerate(states)}
    edges = {}
    for j, s in enumerate(states):
        for i, x in enumerate(s):
            if x <= lo[i]:
                continue
            h = idx.get(s[:i] + (x - 1,) + s[i+1:])
            if h is not None:
                edges.setdefault((i, x), []).append((j, h))
    sweep = [np.array(edges[cell], dtype=np.intp).T for cell in sorted(edges)]
    f = np.zeros(len(states), dtype=object)
    f[idx[lo]] = 1
    d = [0]
    for k in range(1, sum(hi) - sum(lo) + 1):
        g = f.copy()
        for dst, src in sweep:
            g[dst] += g[src]
        f = g - f
        d.append(int(f[idx[hi]]))
    assert d[1] == 1 and d[2] == len(states) - 2 and d[-1] > 0
    return d, len(states)

def coefficients(d):
    # Return the monomial coefficient vector of n! P(t), using
    # P(t) = sum_k (d_k+d_{k-1}) (t falling k)/k!.
    n = len(d)
    scale = factorial(n)
    out = [0] * (n + 1)
    falling = [1]
    for k in range(1, n + 1):
        falling = [a - (k - 1)*b for a, b in
                   zip([0] + falling, falling + [0])]
        c = d[k-1] + (d[k] if k < n else 0)
        w = c * (scale // factorial(k))
        for j, a in enumerate(falling):
            out[j] += w*a
    return scale, out

rows = {}
for gaps in product((2, 3), repeat=3):
    a, b, c = gaps
    mu = (2+a+b+c, 2+b+c, 2+c, 2)
    for pad, r in product((3, 5), (7, 8)):
        N = mu[0] + pad
        if N < 12:
            continue
        d, states = strict_chains(N, r, mu)
        odd = sum(Fraction(d[k], k*(k+1)) for k in range(1, len(d), 2))
        even = sum(Fraction(d[k], k*(k+1)) for k in range(2, len(d), 2))
        linear = odd - even
        scale, p = coefficients(d)
        assert Fraction(p[1], scale) == linear
        assert p[0] == 0 and sum(p) == scale
        assert sum(x << j for j, x in enumerate(p)) == (states + 1)*scale
        bad = [j for j, x in enumerate(p) if x < 0]
        zeros = [j for j in range(1, len(p)) if p[j] == 0]
        key = (N, r, mu)
        rows[key] = (linear, len(d), states, zeros, bad, odd, even)
        print("N,r,mu =", key, "cells =", len(d), "linear =", linear,
              "zero nonconstant degrees =", zeros, "negative degrees =", bad, flush=True)
        if bad:
            print("CERTIFICATE: d[1:] =", d[1:], "negative coefficients =",
                  [(j, str(Fraction(p[j], scale))) for j in bad], flush=True)

assert len(rows) == 30
for r in (7, 8):
    keys = [key for key in rows if key[1] == r]
    for label, fn in (("min", min), ("max", max)):
        key = fn(keys, key=lambda x: rows[x][0])
        print(label, "for r =", r, "key =", key, "linear =", rows[key][0])
key = min(rows, key=lambda x: rows[x][0])
print("Smallest odd-even margin:", key, "odd =", rows[key][5], "even =", rows[key][6])
print("Nonconstant coefficients tested:", sum(v[1] for v in rows.values()))
for label, diffs in [
    ("r:7->8", [rows[N,8,m][0] - v[0] for (N,r,m),v in rows.items() if r == 7]),
    ("pad:3->5", [rows[N+2,r,m][0] - v[0] for (N,r,m),v in rows.items() if N-m[0] == 3])
]:
    print(label, "decrease/tie/increase =", [sum((x>0)-(x<0) == s for x in diffs)
                                           for s in (-1, 0, 1)])
```
