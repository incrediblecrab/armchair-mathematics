```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

buckets = defaultdict(list)
for a in combinations_with_replacement(range(13), 4):
    buckets[tuple(sum(x**k for x in a) for k in (1, 2, 3))].append(a)

cases = defaultdict(list)
base_pairs = 0
for group in buckets.values():
    for a, b in combinations(group, 2):
        base_pairs += 1
        for s in range(7, 11):
            A, B = (tuple(x + s for x in t) for t in (a, b))
            if 13 + sum(A) + sum(B) <= 140:
                cases[A, B].append((a, b, s))

print("tuples:", sum(map(len, buckets.values())),
      "bucket size -> count:", dict(sorted(Counter(map(len, buckets.values())).items())),
      "unshifted pairs:", base_pairs)
print("retained parameter choices:", sum(map(len, cases.values())),
      "distinct shifted pairs:", len(cases))

# Truncated integer series: coefficient d counts weight-d colorings.
K = 25
unit = (1,) + (0,) * (K - 1)

def mul(a, b):
    r = [0] * K
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:K-i]):
                r[i+j] += x*y
    return tuple(r)

def shift(a, c):
    return (0,) * c + a[:K-c]

def exclude(states):
    total = tuple(map(sum, zip(*states)))
    return tuple(tuple(x-y for x, y in zip(total, row)) for row in states)

@cache
def leaves(m, c):
    if not m:
        return unit
    allowed = tuple(int(j != c) for j in range(K))
    return mul(leaves(m-1, c), allowed)

@cache
def short(m):
    return exclude(tuple(shift(leaves(m, c), c) for c in range(K)))

@cache
def long(m):
    return exclude(tuple(shift(short(m)[c], c) for c in range(K)))

def coefficients(A, B):  # A on long arms, B on short arms
    arms = [long(m) for m in A] + [short(m) for m in B]
    rows = []
    for c in range(K):
        row = unit
        for arm in arms:
            row = mul(row, arm[c])
        rows.append(shift(row, c))
    return tuple(map(sum, zip(*rows)))

# Full stable rational function at a field point, not the truncated series.
# z=q^c tracks the root color. Summing z^k over c gives 1/(1-q^k).
def make_evaluator(q, p):
    inv = [None] + [pow((1-pow(q, k, p)) % p, -1, p) for k in range(1, 141)]

    def L(f):
        assert f[0] == 0
        return sum(f[k]*inv[k] for k in range(1, len(f))) % p

    def avoid(f):
        return (L(f),) + tuple(-x % p for x in f[1:])

    @cache
    def short_z(m):
        # The star with parent color c has weight z*(1/(1-q)-z)^m.
        return avoid((0,) + tuple(comb(m, k)*pow(inv[1], m-k, p)*(-1)**k % p
                                  for k in range(m+1)))

    @cache
    def long_z(m):
        return avoid((0,) + short_z(m))

    def evaluate(A, B):
        f = (0, 1)
        for g in [long_z(m) for m in A] + [short_z(m) for m in B]:
            h = [0] * (len(f) + len(g) - 1)
            for i, x in enumerate(f):
                for j, y in enumerate(g):
                    h[i+j] += x*y
            f = tuple(x % p for x in h)
        return L(f)
    return evaluate

points = [(3, 998244353), (9, 998244353)]
evaluators = [make_evaluator(*point) for point in points]
firsts, deltas = Counter(), Counter()
ties = [0] * len(points)
formula_misses = []
survivors = []
seed = ((7, 11, 14, 18), (8, 9, 16, 17))

for (A, B), origins in sorted(cases.items()):
    x, y = coefficients(A, B), coefficients(B, A)
    first = next((i for i in range(K) if x[i] != y[i]), None)
    delta = x[15] - y[15]
    predicted = sum(comb(a, 4) for a in A) - sum(comb(b, 4) for b in B)
    if delta != predicted:
        formula_misses.append((A, B, delta, predicted))
    firsts[first] += 1
    deltas[delta] += 1
    residues = [(ev(A, B), ev(B, A)) for ev in evaluators]
    for j, (u, v) in enumerate(residues):
        ties[j] += (u == v)
    if first is None and all(u == v for u, v in residues):
        survivors.append((A, B))
    n = 13 + sum(A) + sum(B)
    print("n, A, B, multiplicity, first, coefficients at first:",
          n, A, B, len(origins), first, None if first is None else (x[first], y[first]))
    if (A, B) == seed:
        print("seed coefficients 0..24, long A:", x)
        print("seed coefficients 0..24, long B:", y)
        print("seed residues (long A, long B):", list(zip(points, residues)))

print("distinct-pair histograms: first unequal degree", dict(firsts),
      "signed weight-15 gap", dict(sorted(deltas.items())))
print("fourth-binomial formula mismatches:", formula_misses)
print("modular ties by (q,p):", list(zip(points, ties)), "survivors:", survivors)
```
