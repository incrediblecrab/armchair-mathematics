```python
from collections import defaultdict, Counter
from fractions import Fraction
from math import lcm
import numpy as np

N = 14
parts = [tuple(p for p in range(N, 0, -1) if b & (1 << (p-1)))
         for b in range(1 << N)]

# All one-cell additions, grouped by the added cell in row-major order.
edges = defaultdict(list)
for b, lam in enumerate(parts):
    for i, p in enumerate(lam, 1):
        if p > 1 and b & (1 << (p-2)):
            continue
        a = b ^ (1 << (p-1))
        if p > 1:
            a |= 1 << (p-2)
        edges[i, i+p-1].append((a, b))
sweep = [np.array(edges[cell], dtype=np.intp).T for cell in sorted(edges)]

def contained(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def scaled_polynomial(c):
    # Return n! * sum_{s=1}^{n-1} c_s binom(t+1,s+1), low degree first.
    n = len(c) + 1
    a, scale = [c[-1]], 1
    for k in range(n, 0, -1):
        scale *= k
        shift = 2-k
        add = scale*c[k-3] if k >= 3 else 0
        a = ([shift*a[0] + add] +
             [u + shift*v for u, v in zip(a, a[1:])] + [a[-1]])
    return a, scale

for d in (3, 4, 5):
    mu = tuple(range(d, 0, -1))
    mup = (d+1,) + mu[1:]
    start = sum(1 << (p-1) for p in mup)
    ids = []
    for b, lam in enumerate(parts):
        if len(lam) < d+3 or lam[0] < 10 or not contained(mu, lam):
            continue
        # The row ends are all outside mu. An end is maximal exactly
        # when it is in the last row or the next row ends farther left.
        corners = 1 + sum(p-q > 1 for p, q in zip(lam, lam[1:]))
        if corners >= 4:
            ids.append(b)
    ix = np.array(ids, dtype=np.intp)
    sizes = [sum(parts[b]) - sum(mup) for b in ids]
    M = max(sizes)
    D = lcm(*range(1, M+2))
    C = np.empty((M, len(ids)), dtype=object)
    v = np.zeros(1 << N, dtype=object)
    v[start] = 1
    P = np.zeros(len(ids), dtype=object)
    Q = P.copy()
    for s in range(1, M+1):
        z = v.copy()
        # Each containment has exactly one path adding its cells in
        # row-major order, so this is the inclusive containment sum.
        for lo, hi in sweep:
            z[hi] += z[lo]
        v = z-v
        C[s-1] = v[ix]
        sign = 1 if s % 2 else -1
        assert D % (s*(s+1)) == 0
        P += (sign*(D//(s*(s+1)))) * C[s-1]
        Q += (sign*(D//s)) * C[s-1]

    order = range(len(ids))
    def describe(i):
        return (parts[ids[i]], Fraction(P[i], D), Fraction(Q[i], D))
    imin = min(order, key=lambda i: P[i])
    iq = min(order, key=lambda i: Q[i])
    ir = min((i for i in order if Q[i] > 0),
             key=lambda i: Fraction(P[i], Q[i]), default=None)
    print("d =", d, "endpoints =", len(ids), "P cells =", (min(sizes)+1, M+1))
    print("by width (width, count, minimum LP):",
          [(w, len(group), str(Fraction(min(P[i] for i in group), D)))
           for w in range(10, 15)
           if (group := [i for i in order if parts[ids[i]][0] == w])])
    print("linear signs (negative, zero, positive):",
          {name: (sum(a < 0 for a in v1), sum(a == 0 for a in v1),
                  sum(a > 0 for a in v1)) for name, v1 in [('P', P), ('Q', Q)]})
    print("LP vs LQ (<,=,>):", tuple(sum(test(p,q) for p,q in zip(P,Q))
          for test in (int.__lt__, int.__eq__, int.__gt__)))
    print("minimum LP:", describe(imin), "minimum LQ:", describe(iq))
    if ir is not None:
        print("minimum LP/LQ:", str(Fraction(P[ir], Q[ir])), describe(ir))
    for i in {imin, iq, ir} - {None}:
        lam = parts[ids[i]]
        ideals = sum(contained(mup, nu) and contained(nu, lam) for nu in parts)
        assert ideals == 2 + C[1, i]

    signs = Counter()
    printed = False
    for i, m in enumerate(sizes):
        c = C[:m, i].tolist()
        assert c[0] == 1 and c[-1] > 0 and not any(C[m:, i])
        a, f = scaled_polynomial(c)
        assert a[0] == 0 and sum(a) == f and a[1]*D == P[i]*f
        for u in a[1:]:
            signs[(u > 0) - (u < 0)] += 1
        if not printed and (min(a) < 0 or Q[i] < 0):
            print("CANDIDATE:", "mu =", mu, "mu' =", mup, "(lambda,LP,LQ) =", describe(i))
            print("negative P coefficients:",
                  [(j, str(Fraction(u, f))) for j, u in enumerate(a) if u < 0])
            print("Q strict-chain certificate c_1,...,c_m =", c)
            printed = True
    print("all positive-degree P coefficients (negative, zero, positive):",
          tuple(signs[k] for k in (-1, 0, 1)), flush=True)
```
