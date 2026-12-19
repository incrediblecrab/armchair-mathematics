```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod

def sd(parts):
    return {(i, j) for i, length in enumerate(parts, 1)
            for j in range(i, i + length)}

def marked_tails(D, mark, T):
    cells = sorted(D)
    ideals = [0]
    for i, (r, c) in enumerate(cells):
        pred = sum(1 << j for j, (u, v) in enumerate(cells[:i])
                   if u == r or v == c)
        ideals += [m | (1 << i) for m in ideals if m & pred == pred]

    idx = {m: j for j, m in enumerate(ideals)}
    edges = []
    for i in range(len(cells)):
        b = 1 << i
        edges.append([(idx[m ^ b], j) for j, m in enumerate(ideals)
                      if m & b and (m ^ b) in idx])
    omit = [j for j, m in enumerate(ideals) if not m & (1 << cells.index(mark))]
    f = [0] * len(ideals)
    g = f.copy()
    f[idx[0]] = g[idx[(1 << len(cells)) - 1]] = 1
    lower, upper = [], []
    for q in range(T + 1):
        # f[I] = P_I(q); g[I] = P_{D\I}(q).
        lower.append([f[j] for j in omit])
        upper.append([g[j] for j in omit])
        if q < T:
            for group in edges:
                for lo, hi in group:
                    f[hi] += f[lo]
            for group in reversed(edges):
                for lo, hi in group:
                    g[lo] += g[hi]
    tails = [[sum(a*b for a, b in zip(lower[s], upper[t-s]))
              for s in range(t + 1)] for t in range(T + 1)]
    assert all(row[-1] == 0 and all(a >= b for a, b in zip(row, row[1:]))
               for row in tails)
    return tails

def direct_small_count(lam, mu, t):
    # Independent count on the glued diagram: t-1 nested intermediate
    # strict partitions, choosing their part lengths one row at a time.
    states = {(lam[0] + 1,) * (t - 1): 1}
    for lo, hi in zip(mu + (0,) * (len(lam) - len(mu)), lam):
        states = {
            row: sum(count for prev, count in states.items()
                     if all(x == 0 or x < y for x, y in zip(row, prev)))
            for row in combinations_with_replacement(range(lo, hi + 1), t - 1)
        }
    return sum(states.values())

def coefficients(values, n):
    c = []
    while values:
        c.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    assert len(c) == n + 2 and c.pop() == 0
    assert c[0] == 0 and c[1] == 1 and all(v > 0 for v in c[1:])
    lin = sum(Fraction((-1)**(k-1) * c[k], k) for k in range(1, n+1))

    # Integer monomial coefficients of n! P(t), from the Newton expansion.
    scale = factorial(n)
    a = [0] * (n + 1)
    falling = [1]
    for k, v in enumerate(c):
        weight = v * (scale // factorial(k))
        for r, u in enumerate(falling):
            a[r] += weight * u
        falling = [u-k*v for u, v in zip([0]+falling, falling+[0])]
    assert a[0] == 0 and Fraction(a[1], scale) == lin
    return lin, a, c

nu = (4, 2)
cores = [(8, 6, 4, 3, 1), (8, 7, 4, 3, 1)]
blocks = [sd(C) - sd(nu) for C in cores]
T = 4*9 + max(map(len, blocks)) + 1
B = [marked_tails(D, (1, 8), T) for D in blocks]

print("h w | linear(C2=6) linear(C2=7) | added-cell effect | positive degrees / degree")
for h in (2, 3, 4):
    for w in (3, 6, 9):
        c = 8 + h
        rect = {(i, j) for i in range(1, h+1) for j in range(c, c+w)}
        A = marked_tails(rect, (h, c), h*w + len(blocks[1]) + 1)
        den = prod(i+j-1 for i in range(1, h+1) for j in range(1, w+1))
        for t, row in enumerate(A):
            assert den * row[0] == prod(t+i+j-2 for i in range(1, h+1)
                                        for j in range(1, w+1))
        linear, signs = [], []
        for C, D, tail in zip(cores, blocks, B):
            lam = tuple(c+w-i for i in range(1, h+1)) + C
            mu = tuple(c-i for i in range(1, h+1)) + nu
            bottom = {(r+h, j+h) for r, j in D}
            assert sd(lam) - sd(mu) == rect | bottom
            assert [(r, j) for r, j in rect if (r+1, j) in bottom] == [(h, c)]
            n = len(rect) + len(D)
            P = [sum((A[t][s] - A[t][s+1]) * tail[t][s] for s in range(t))
                 for t in range(n + 2)]
            for t in (2, 3):
                assert P[t] == direct_small_count(lam, mu, t)
            lin, a, diffs = coefficients(P, n)
            linear.append(lin)
            signs.append(f"{sum(v > 0 for v in a[1:])}/{n}")
            for r, v in enumerate(a):
                if v < 0:
                    print("COUNTEREXAMPLE:", lam, mu, "degree", r,
                          "coefficient", Fraction(v, factorial(n)),
                          "forward differences from k=0:", diffs)
        effect = (linear[1] > linear[0]) - (linear[1] < linear[0])
        print(h, w, "|", *linear, "|", {-1:"decrease", 0:"equal", 1:"increase"}[effect],
              "|", *signs, flush=True)
```
