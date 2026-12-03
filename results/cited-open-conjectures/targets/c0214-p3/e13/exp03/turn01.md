```python
from collections import defaultdict
from fractions import Fraction
from itertools import zip_longest
from math import comb, factorial
import numpy as np

N = 16
M = 1 << N
parts = [tuple(p for p in range(N, 0, -1) if m & (1 << (p-1))) for m in range(M)]
pop = np.array([m.bit_count() for m in range(M)], dtype=np.intp)

def inside(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def geometry(lam, mu):
    rows = [(i, i+y, i+x-1) for i, (x, y) in
            enumerate(zip_longest(lam, mu, fillvalue=0)) if x > y]
    for (i, a, b), (j, c, e) in zip(rows, rows[1:]):
        if j != i+1 or max(a, c) > min(b, e):
            return None
    minima = [(i, a) for k, (i, a, b) in enumerate(rows)
              if k == 0 or not rows[k-1][1] <= a <= rows[k-1][2]]
    maxima = [(i, b) for k, (i, a, b) in enumerate(rows)
              if k+1 == len(rows) or not rows[k+1][1] <= b <= rows[k+1][2]]
    # The skew diagram is order-convex; each saturated step raises i+j by one.
    lengths = [j+e-i-a+1 for i, a in minima for j, e in maxima if i <= j and a <= e]
    return sum(b-a+1 for _, a, b in rows), min(lengths), max(lengths)

def cell_edges(states):
    groups = []
    for p in range(N):
        # Extend a part p to p+1; p=0 appends a row of length one.
        u = states[(states & (1 << p)) == 0]
        if p:
            u = u[(u & (1 << (p-1))) != 0]
        row = pop[u >> p]
        for i in range(N-p):
            v = u[row == i]
            if v.size:
                groups.append(((i, i+p), v, v + (1 << max(p-1, 0))))
    return [(u, v) for _, u, v in sorted(groups, key=lambda g: g[0])]

def differences(ys):
    c = []
    while ys:
        c.append(ys[0])
        ys = [b-a for a, b in zip(ys, ys[1:])]
    return c

def monomials(c):
    # Return integer coefficients of d! * sum_j c[j] binom(t,j).
    p = [c[-1]]
    scale = 1
    for j in range(len(c)-2, -1, -1):
        scale *= j+1
        p = [scale*c[j]-j*p[0]] + [x-j*y for x, y in zip(p, p[1:])] + [p[-1]]
    return p

def run(mu):
    start = sum(1 << (p-1) for p in mu)
    states = np.array([m for m, p in enumerate(parts) if inside(mu, p)], dtype=np.intp)
    edges = cell_edges(states)
    spec, by_h = {}, defaultdict(list)
    for m in map(int, states):
        if parts[m][0] != N:
            continue
        g = geometry(parts[m], mu)
        if g is not None:
            d, low, h = g
            if low < h and d > 2*h and (d-h) % 2:
                spec[m] = g
                by_h[h].append(m)

    f = np.zeros(M, dtype=object)
    f[start] = 1
    sh, sh1 = {}, {}
    for k in range(1, 33):
        for u, v in reversed(edges):
            f[v] += f[u]
        assert all(f[m] == 0 for m in by_h[k+1])
        for m in by_h[k]:
            sh[m] = int(f[m])
        for m in by_h[k-1]:
            sh1[m] = int(f[m])

    scores = {}
    for m, (d, low, h) in spec.items():
        s = d-h
        a, b = sh[m], sh1[m]-(d+1)*sh[m]
        assert a > 0 and b >= 0
        scores[m] = Fraction(a, comb(d-1, s)) - Fraction(b, comb(d-1, s-1))
    ranked = sorted(scores, key=lambda m: (-scores[m], m))
    top = ranked[:16]
    print("mu", mu, "eligible", len(ranked), "positive/zero/negative scores",
          tuple(sum((x > 0)-(x < 0) == sign for x in scores.values()) for sign in (1, 0, -1)))
    print("score max / 16th / min", *(str(scores[m]) for m in (top[0], top[-1], ranked[-1])),
          "cutoff tie size", sum(x == scores[top[-1]] for x in scores.values()))
    print("shortlist masks, decreasing score then increasing mask", top, flush=True)

    upper = tuple(map(max, zip_longest(*(parts[m] for m in top), fillvalue=0)))
    keep = np.array([inside(p, upper) for p in parts], dtype=bool)
    weak_edges = [(u[keep[v]], v[keep[v]]) for u, v in edges if np.any(keep[v])]
    f = np.zeros(M, dtype=object)
    f[start] = 1
    ys = {m: [0] for m in top}
    for t in range(1, max(spec[m][0] for m in top)+2):
        for u, v in weak_edges:
            f[v] += f[u]
        for m in top:
            ys[m].append(int(f[m]))

    slopes, remainders = {}, {}
    counts = [0, 0, 0]
    for m in top:
        d, low, h = spec[m]
        s = d-h
        y = ys[m][:d+2]
        assert y[1] == 1 and y[2] == sum(inside(parts[u], parts[m]) for u in states)
        c = differences(y)
        assert c.pop() == 0 and all(x > 0 for x in c[1:])
        p = monomials(c)
        den = factorial(d)
        assert p[0] == 0 and sum(p) == den
        for r in range(1, d+1):
            counts[(p[r] > 0)-(p[r] < 0)+1] += 1
        slopes[m] = Fraction(p[1], den)

        # Independently recover the descent numbers from the weak evaluations.
        w = [(-1)**j * comb(d+1, j) for j in range(d+1)]
        A = [sum(w[j]*y[k+1-j] for j in range(k+1)) for k in range(d+1)]
        assert all(x >= 0 for x in A) and not any(A[s+1:])
        assert A[s] == sh[m] and A[s-1] == sh1[m]-(d+1)*sh[m]
        terms = [Fraction((-1)**k*A[k], comb(d-1, k)) for k in range(s+1)]
        remainders[m] = sum(terms[:-2])
        assert sum(terms[-2:]) == -scores[m]
        assert remainders[m]-scores[m] == d*slopes[m]

        if any(x < 0 for x in p):
            print("WITNESS lambda", parts[m], "mu", mu,
                  "negative coefficients", [(r, str(Fraction(x, den))) for r, x in enumerate(p) if x < 0])
            print("Omega(0)..Omega(d)", y[:-1], "forward differences", c, flush=True)

    print("nonconstant coefficients negative/zero/positive", counts)
    print("remaining descent sum negative/zero/positive",
          tuple(sum((x > 0)-(x < 0) == sign for x in remainders.values()) for sign in (-1, 0, 1)))
    for title, m in [("highest score", top[0]), ("minimum slope", min(top, key=slopes.get)),
                     ("maximum slope", max(top, key=slopes.get))]:
        print(title, "lambda", parts[m], "(d, shortest, longest)", spec[m],
              "S(h),S(h+1)", sh[m], sh1[m], "last two terms combined", str(-scores[m]),
              "earlier terms", str(remainders[m]), "slope", str(slopes[m]))
    print(flush=True)

for seed in ((11, 9, 4, 1), (12, 8, 7, 3)):
    run(seed)
```
