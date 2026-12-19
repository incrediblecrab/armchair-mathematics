```python
from functools import cache
from collections import Counter
from math import comb, factorial, gcd, prod
import numpy as np

n = 12
shapes = [(5, 4, 2, 1), (5, 3, 2, 1, 1)]

def partitions(s, cap):
    if s == 0:
        yield ()
    else:
        for a in range(min(s, cap), 0, -1):
            for tail in partitions(s-a, a):
                yield (a,) + tail

parts = list(partitions(n, n))
assert len(parts) == 77

def dominated(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1, n+1))

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    r = len(lam)
    beta = tuple(a+r-1-i for i, a in enumerate(lam))
    ans = 0
    for i, b in enumerate(beta):
        c = b-rho[0]
        if c < 0 or c in beta:
            continue
        moved = sorted(beta[:i]+beta[i+1:]+(c,), reverse=True)
        nu = tuple(v for j, x in enumerate(moved) if (v := x-r+1+j) > 0)
        height = sum(c < x < b for x in beta)
        ans += (-1)**height * character(nu, rho[1:])
    return ans

X = np.array([[character(lam, rho) for rho in parts] for lam in parts], dtype=object)
z = [prod(a**m * factorial(m) for a, m in Counter(rho).items()) for rho in parts]
class_size = np.array([factorial(n)//v for v in z], dtype=object)
assert np.array_equal((X*class_size) @ X.T, factorial(n)*np.eye(len(parts), dtype=object))

def integral_solve(rows):
    # Positive-definite Gram matrix; primitive integer row elimination.
    m = len(rows)
    for k in range(m):
        pivot = rows[k][k]
        assert pivot
        for i in range(k+1, m):
            a = rows[i][k]
            if not a:
                continue
            g = gcd(pivot, a)
            u, v = pivot//g, a//g
            tail = [u*x-v*y for x, y in zip(rows[i][k+1:], rows[k][k+1:])]
            content = gcd(*tail) or 1
            rows[i][k:] = [0]+[x//content for x in tail]
    x = [0]*m
    for i in reversed(range(m)):
        rhs = rows[i][-1]-sum(rows[i][j]*x[j] for j in range(i+1, m))
        x[i], rem = divmod(rhs, rows[i][i])
        assert rem == 0
    return x

def differences(seq):
    ans = []
    while seq:
        ans.append(seq[0])
        seq = [b-a for a, b in zip(seq, seq[1:])]
    return ans

for mu in shapes:
    ideal = [lam for lam in parts if lam != mu and dominated(lam, mu)] + [mu]
    Y = X[[parts.index(lam) for lam in ideal], :]
    cells = [(width-col, 1+sum(w >= col for w in mu[i+1:]))
             for i, width in enumerate(mu) for col in range(1, width+1)]
    samples = []
    for j in range(1, 15):
        # n! j^n times the Schur Gram matrix from (2.1) at h=-j, q=1.
        weights = class_size * np.array([j**(n-len(rho)) for rho in parts], dtype=object)
        G = (Y*weights) @ Y.T
        lead = prod(-a-j*b for a, b in cells)
        rows = [list(row[:-1])+[-lead*row[-1]] for row in G.tolist()[:-1]]
        samples.append(integral_solve(rows)+[lead])
    polys = []
    for col in zip(*samples):
        d = differences(list(col[:13]))
        assert sum(comb(13, i)*v for i, v in enumerate(d)) == col[13]
        polys.append(d)
    def values(h):
        return [sum((-1)**i*comb(h+i, i)*v for i, v in enumerate(d)) for d in polys]

    print("mu", mu, "dominated", len(ideal), "outside (identically zero)", 77-len(ideal))
    for h in range(1, 9):
        vals = values(h)
        assert vals[-1] == prod(h*b-a for a, b in cells)
        positives = [(v, lam) for lam, v in zip(ideal, vals) if v > 0]
        zeros = [lam for lam, v in zip(ideal, vals) if v == 0]
        negatives = [(lam, v) for lam, v in zip(ideal, vals) if v < 0]
        print("h", h, "positive", len(positives), "min positive (value,lambda)", min(positives, default=None),
              "dominated zeros", zeros, "negative", negatives)
    # Same screen beyond the requested window: Newton coefficients at h=8.
    tails = [differences(list(col)) for col in zip(*(values(h) for h in range(8, 21)))]
    print("at h=8: minimum constant and minimum higher forward difference across ideal:",
          min(d[0] for d in tails), min(v for d in tails for v in d[1:]))
```
