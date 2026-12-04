```python
from functools import cache
from itertools import accumulate
from collections import Counter
from math import comb, factorial, prod
import numpy as np

mu = (6, 4, 3, 1)
n = sum(mu)
A = sum(comb(a, 2) for a in mu)
assert (n, A) == (14, 24)

def partitions(m, cap):
    if m == 0:
        yield ()
    for a in range(min(m, cap), 0, -1):
        for rest in partitions(m-a, a):
            yield (a,) + rest

def prefixes(lam):
    return tuple(accumulate(lam + (0,) * (n-len(lam))))

classes = list(partitions(n, n))
shapes = [v for v in classes if v != mu and
          all(a <= b for a, b in zip(prefixes(v), prefixes(mu)))] + [mu]
h = len(shapes)
targets = [(i, v) for i, v in enumerate(shapes) if len(v) >= 6]
print("Gram dimension, targets:", h, len(targets))

@cache
def hooks(lam, a):
    L = len(lam)
    beads = tuple(x+L-1-i for i, x in enumerate(lam))
    out = []
    for b in beads:
        c = b-a
        if c < 0 or c in beads:
            continue
        moved = sorted((set(beads)-{b}) | {c}, reverse=True)
        nu = tuple(x for i, y in enumerate(moved) if (x := y-L+1+i))
        out.append((nu, (-1)**sum(c < y < b for y in beads)))
    return out

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    return sum(sign * chi(nu, rho[1:]) for nu, sign in hooks(lam, rho[0]))

C = np.array([[chi(v, rho) for rho in classes] for v in shapes], dtype=np.int64)
fact = factorial(n)
sizes, det, weights = [], [], []
for rho in classes:
    m = Counter(rho)
    z = prod(a**u * factorial(u) for a, u in m.items())
    sizes.append(fact // z)
    p = [1] + [0]*n
    for a in rho:
        for i in range(n, a-1, -1):
            p[i] -= p[i-a]
    det.append(p)
    weights.append([1, m[1], comb(m[1]+1, 2)+m[2]])
sizes, det, weights = (np.array(x, dtype=np.int64) for x in (sizes, det, weights))
assert np.array_equal((C*sizes) @ C.T, fact*np.eye(h, dtype=np.int64))
# Character orthogonality and Cauchy-Schwarz bound the absolute dot-product sums.
assert fact * comb(n, n//2) * comb(n+1, 2) < 2**63
M = [[], [], []]
for j in range(3):
    for i in range(n+1):
        v = (C * (sizes * det[:, i] * weights[:, j])) @ C.T
        assert np.all(v % fact == 0)
        M[j].append((v[:-1] // fact).astype(object))

# Top Schur coordinate from (1.1), modulo t^3.
top = [[0]*(A+1) for _ in range(3)]
top[0][0] = 1
for row, width in enumerate(mu):
    for col in range(1, width+1):
        a = width-col
        b = 1+sum(w >= col for w in mu[row+1:])
        for j in range(2, b-1, -1):
            for i in range(a, A+1):
                top[j][i] -= top[j-b][i-a]

# M[0][0] is the identity on the lower coordinates. Solve in increasing
# (t-degree,q-degree), then verify the entire residual beyond the degree bound.
X = np.zeros((3, A+1, h), dtype=object)
X[:, :, -1] = top
for j in range(3):
    for i in range(A+n+1):
        residual = np.zeros(h-1, dtype=object)
        for e in range(j+1):
            for a in range(max(0, i-A), min(i, n)+1):
                if (e, a) != (0, 0):
                    residual += M[e][a] @ X[j-e, i-a]
        if i <= A:
            X[j, i, :-1] = -residual
        else:
            assert not np.any(residual), (j, i)

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

stats = {}
def record(region, v):
    rec = stats.setdefault(region, [0, 0, 0, None, None])
    rec[(v > 0) - (v < 0) + 1] += 1
    rec[3] = v if rec[3] is None else min(rec[3], v)
    if v > 0:
        rec[4] = v if rec[4] is None else min(rec[4], v)

bad_regions = []
negative_B = []
zero_example = None
finite_decreases = 0
example = (6, 4, 1, 1, 1, 1)
for idx, lam in targets:
    G = []
    for j in range(3):
        g = [int(x) for x in X[j, :, idx]] + [0]*160
        for _ in range(n):
            g = list(accumulate(g))
        G.append(g)
    def terms(r, s):
        return G[0][3*r+2+2*s], G[1][2*r+1+s], G[2][r]
    def B(r, s):
        v = sum(terms(r, s))
        if v < 0 and len(negative_B) < 10:
            negative_B.append((lam, r+1+s, 3*r+2+2*s, terms(r, s), v))
        return v

    if lam == example:
        print("Example lambda:", lam, "X2 ascending in q:", X[2, :, idx].tolist())
        print("Example (r,s), three summands, B:",
              [(rs, terms(*rs), B(*rs)) for rs in [(0, 1), (1, 0), (2, 0), (2, 1)]])
    for r in range(A):
        prev = None
        for s in range(A):
            v = B(r, s)
            record("finite B", v)
            finite_decreases += int(prev is not None and v < prev)
            prev = v
            if v == 0:
                t = terms(r, s)
                size = max(map(abs, t))
                if zero_example is None or size > zero_example[0]:
                    zero_example = size, lam, r, s, t
        ds = differences([B(r, A+s) for s in range(n)])
        for v in ds:
            record("tail differences", v)
        if min(ds) < 0:
            bad_regions.append(("tail", lam, r, min(ds)))

    grid = [[B(A+r, s) for s in range(n)] for r in range(n)]
    by_s = [differences(row) for row in grid]
    qmin = None
    for b in range(n):
        for a, v in enumerate(differences([row[b] for row in by_s])):
            if a+b >= n:
                assert v == 0
            else:
                record("quadrant mixed differences", v)
                qmin = v if qmin is None else min(qmin, v)
    if qmin < 0:
        bad_regions.append(("quadrant", lam, qmin))

print("Region: [negative, zero, positive, minimum, smallest positive]")
for name, counts in stats.items():
    print(name, counts)
print("Finite adjacent decreases in s:", finite_decreases)
print("Largest finite cancellation yielding zero (size,lambda,r,s,terms):", zero_example)
print("Uncertified regions:", len(bad_regions), bad_regions[:12])
print("Actual negative samples (lambda,k,d,terms,B):", negative_B)
```
