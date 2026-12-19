```python
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb, factorial, prod
try:
    from math import sumprod
except ImportError:
    from operator import mul
    def sumprod(a, b):
        return sum(map(mul, a, b))

seed = (24, 15, 7, 2)
states = sorted(p[::-1] + (0,) * (4-k)
                for k in range(5) for p in combinations(range(1, 29), k))
index = {p: i for i, p in enumerate(states)}
outer = [p for p in states if p[3]]
assert len(outer) == comb(28, 4)

# Increase row lengths from top to bottom. For each contained pair
# this coordinate order gives exactly one path through valid shapes.
edges = [[] for _ in range(4)]
covers = [[] for _ in states]
for i, p in enumerate(states):
    for j in range(4):
        q = p[:j] + (p[j]-1,) + p[j+1:]
        if q in index:
            h = index[q]
            edges[j].append((i, h))
            covers[i].append(h)

extensions = [1]
for pred in covers[1:]:
    extensions.append(sum(extensions[h] for h in pred))

F = [[1] + [0] * (len(states)-1)]
for t in range(1, max(map(sum, outer)) + 2):
    v = F[-1].copy()
    for axis in edges:
        for i, h in axis:
            v[i] += v[h]
    F.append(v)
assert all(x == 1 for x in F[1])

for n in range(4, 26):
    i = index[(n+3, n+1, n-1, n-3)]
    shifts = [a+b-2 for a in range(1, 5) for b in range(1, n+1)]
    den = prod(c+1 for c in shifts)
    for t in (2, 3, 11, 37):
        assert F[t][i] * den == prod(t+c for c in shifts)

def counts(p, r):
    m = sum(p)-r
    i = index[p]
    v = [F[t][i] for t in range(m+3)]
    if r == 1:
        return [v[t]-v[t-1] for t in range(2, m+3)]
    return [v[t]-2*v[t-1]+v[t-2] for t in range(2, m+3)]

def weights(m, degrees):
    # W[k][i] = m! times [t^k] of the Lagrange basis at node i+2.
    nodes = range(2, m+3)
    poly = [1]
    for a in nodes:
        poly = [u-a*v for u, v in zip([0]+poly, poly+[0])]
    W = {k: [] for k in degrees}
    for i, a in enumerate(nodes):
        q = [0]*m + [1]
        for k in range(m, 0, -1):
            q[k-1] = poly[k] + a*q[k]
        assert poly[0] == -a*q[0]
        s = (-1)**(m-i) * comb(m, i)
        for k in W:
            W[k].append(s*q[k])
    return W

def certificate(p, r, k, numerator, y):
    print("NEGATIVE: lambda =", p, "mu =", (r,), "degree =", k,
          "coefficient =", Fraction(numerator, factorial(sum(p)-r)), flush=True)
    print("Counts in order t=2,...,m+2:", y, flush=True)
    raise SystemExit

for r in (1, 2):
    m = sum(seed)-r
    y = counts(seed, r)
    # Independent binary-filling count: choose an ideal between mu and lambda.
    assert y[0] == sum(q[0] >= r and all(x <= z for x, z in zip(q, seed))
                       for q in states)
    W = weights(m, range(m+1))
    c = [sumprod(W[k], y) for k in range(m+1)]
    assert c[0] == 0 and sum(c) == factorial(m) and c[-1] == extensions[index[seed]]
    print("Seed: r =", r, "degree =", m, "counts at 2,3,4 =", y[:3],
          "linear =", Fraction(c[1], factorial(m)),
          "zero nonconstant degrees =", [k for k in range(1, m+1) if c[k] == 0],
          flush=True)
    for k, z in enumerate(c):
        if z < 0:
            certificate(seed, r, k, z, y)

groups = defaultdict(list)
for p in outer:
    for r in (1, 2):
        groups[sum(p)-r].append((p, r))

lo, hi = {}, {}
linear_signs = Counter()
for m, group in sorted(groups.items()):
    w = weights(m, (1,))[1]
    den = factorial(m)
    for p, r in group:
        y = counts(p, r)
        z = sumprod(w, y)
        if z < 0:
            certificate(p, r, 1, z, y)
        v = Fraction(z, den)
        linear_signs[r, (z > 0) - (z < 0)] += 1
        if r not in lo or v < lo[r][0]:
            lo[r] = (v, p)
        if r not in hi or v > hi[r][0]:
            hi[r] = (v, p)
for r in (1, 2):
    print("Linear screen: r =", r, "positive =", linear_signs[r, 1],
          "zero =", linear_signs[r, 0], "minimum =", lo[r], "maximum =", hi[r],
          flush=True)

positive = Counter()
zeros = Counter()
for m, group in sorted(groups.items()):
    W = weights(m, range(m+1))
    den = factorial(m)
    for p, r in group:
        y = counts(p, r)
        c = [sumprod(w, y) for w in W.values()]
        assert c[0] == 0 and sum(c) == den and c[-1] == extensions[index[p]]
        for k in range(1, m+1):
            if c[k] < 0:
                certificate(p, r, k, c[k], y)
            if c[k] == 0:
                zeros[r, k] += 1
            else:
                positive[r] += 1
for r in (1, 2):
    print("Full screen: r =", r, "polynomials =", len(outer),
          "positive coefficients =", positive[r],
          "nonconstant zeros by degree =", {k:v for (s,k),v in zeros.items() if s == r},
          "negative coefficients = 0", flush=True)
```
