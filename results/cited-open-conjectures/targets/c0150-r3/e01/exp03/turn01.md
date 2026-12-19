```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
import networkx as nx
import numpy as np

def rooted(T, v, parent=None):
    return tuple(sorted(rooted(T, w, v) for w in T[v] if w != parent))

trees = list(nx.nonisomorphic_trees(11))
shapes, endpoints = [], []
for T in trees:
    reps = {}
    for v in sorted(T):
        reps.setdefault(rooted(T, v), v)
    shapes.append(sorted(reps))
    endpoints.append([reps[s] for s in sorted(reps)])
assert len(trees) == 235
assert len(set(s for group in shapes for s in group)) == sum(map(len, shapes)) == 1842

def tables(p, q):
    # F(q^c) counts colorings with root color c. Summing over c sends
    # z^k to 1/(1-q^k); evaluate this rational expression in F_p.
    L = [0] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 23)]

    @cache
    def F(s):
        f = [0, 1]
        for child in s:
            g = F(child)
            total = sum(x * y for x, y in zip(g, L)) % p
            factor = [total] + [-x for x in g[1:]]
            h = [0] * (len(f) + len(g) - 1)
            for i, x in enumerate(f):
                for j, y in enumerate(factor):
                    h[i+j] += x*y
            f = [x % p for x in h]
        return tuple(f)

    assert 11 * (p-1)**2 < 2**63
    W = np.array([[L[i+j] for j in range(1, 12)] for i in range(1, 12)],
                 dtype=np.int64)
    rows = [np.array([F(s)[1:] for s in group], dtype=np.int64) for group in shapes]
    totals = [f @ np.array(L[1:12], dtype=np.int64) % p for f in rows]
    assert all(np.all(t == t[0]) for t in totals)
    return rows, [(f @ W) % p for f in rows], [int(t[0]) for t in totals]

points = [(1000003, 2), (469762049, 3)]  # (prime, q)
data = [tables(p, q) for p, q in points]
groups = attachments = comparisons = first_ties = 0
survivors = []
for i, j in combinations_with_replacement(range(len(trees)), 2):
    mats = [(rows[i] @ moments[j].T) % p
            for (p, q), (rows, moments, totals) in zip(points, data)]
    n, m = mats[0].shape
    seen1, seen2 = Counter(), defaultdict(list)
    k = 0
    for a in range(n):
        for b in range(a if i == j else 0, m):
            key = (int(mats[0][a, b]), int(mats[1][a, b]))
            first_ties += seen1[key[0]]
            seen1[key[0]] += 1
            for old in seen2[key]:
                survivors.append((i, j, old, (a, b), key))
            seen2[key].append((a, b))
            k += 1
    groups += 1
    attachments += k
    comparisons += k * (k-1) // 2

assert groups == 27730 and attachments == 1697403
print("unrooted halves, rooted types, fixed-half groups, attachments:",
      len(trees), sum(map(len, shapes)), groups, attachments)
print("within-group pairs of distinct attachments:", comparisons)
print("tied pairs at first evaluation:", first_ties)
print("tied pairs at both evaluations:", len(survivors))

# Independent exact check for survivors: inclusion-exclusion on edges.
# The state records the root component size and the other component sizes.
@cache
def forests(s):
    states = {(1, ()): 1}
    for child in s:
        out = Counter()
        for (r, x), u in states.items():
            for (t, y), v in forests(child).items():
                tail = tuple(sorted(x + y))
                out[r, tuple(sorted(tail + (t,)))] += u*v
                out[r+t, tail] -= u*v
        states = {k: v for k, v in out.items() if v}
    return states

D = [1]
for k in range(1, 23):
    D = [a-b for a, b in zip(D + [0]*k, [0]*k + D)]

@cache
def cleared_term(parts):
    a = D.copy()
    for k in parts:
        for i in range(k, len(a)):
            a[i] += a[i-k]
        assert not any(a[-k:])
        del a[-k:]
    return a

@cache
def numerator(s):
    counts = Counter()
    for (r, tail), v in forests(s).items():
        counts[tuple(sorted(tail + (r,)))] += v
    result = [0] * (len(D)-22)
    for parts, v in counts.items():
        if v:
            for k, x in enumerate(cleared_term(parts)):
                result[k] += v*x
    return tuple(result)

def evaluate(poly, q, p):
    v = 0
    for x in reversed(poly):
        v = (v*q + x) % p
    return v

exact = 0
for i, j, old, new, key in survivors:
    nums = []
    for a, b in (old, new):
        joined = tuple(sorted(shapes[i][a] + (shapes[j][b],)))
        N = numerator(joined)
        for h, (p, q) in enumerate(points):
            totals = data[h][2]
            expected = (totals[i]*totals[j] - key[h]) % p
            assert evaluate(N, q, p) == expected * evaluate(D, q, p) % p
        nums.append(N)
    if nums[0] == nums[1]:
        exact += 1
        print("EXACT COLLISION; disjoint copies of halves with edge lists:",
              sorted(trees[i].edges()), sorted(trees[j].edges()))
        print("joining endpoints (in first half, in second half):",
              [(endpoints[i][a], endpoints[j][b]) for a, b in (old, new)])
        print("common numerator over prod_{k=1}^{22}(1-q^k), ascending:", nums[0])
print("exact fixed-half collision pairs:", exact)
```
