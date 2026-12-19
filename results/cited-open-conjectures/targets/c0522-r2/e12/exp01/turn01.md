```python
from itertools import combinations, permutations, product
from functools import cache
from collections import defaultdict
import numpy as np

V = tuple(range(12))
E = (set(combinations(range(4), 2)) - {(0, 1)})
E |= set(product(range(5, 8), range(8, 11))) - {(5, 8)}
E |= {(0, 4), (1, 4), (5, 11), (8, 11), (4, 11)}
adj = [0] * 12
for a, b in E:
    adj[a] |= 1 << b
    adj[b] |= 1 << a
assert all(m.bit_count() == 3 for m in adj)

@cache
def P(m):
    if not m:
        return 1
    v = m & -m
    rest = m ^ v
    nbr = rest & adj[v.bit_length() - 1]
    total = 0
    while nbr:
        w = nbr & -nbr
        total += P(rest ^ w)
        nbr ^= w
    return total

full = (1 << 12) - 1
print("F: perfect matchings, using bridge:",
      P(full), P(full ^ (1 << 4) ^ (1 << 11)))

# W[T,b] or W[T,b,c] counts internal matchings on the larger shore
# after exposing the indicated vertices for ordered cross partners.
def weights(size):
    masks = [sum(1 << v for v in T) for T in combinations(V, size)]
    arity = 12 - size
    W = np.zeros((len(masks),) + (12,) * arity, dtype=np.int64)
    for i, m in enumerate(masks):
        for partners in permutations([v for v in V if m >> v & 1], arity):
            W[(i,) + partners] = P(m ^ sum(1 << v for v in partners))
    return W, np.array([P(m) for m in masks], dtype=np.int64)

def stats(total, using):
    gap = total[:, None] - using
    assert np.all(gap >= 0)
    supported = using > 0
    return (len(total), int(np.count_nonzero(total)), int(supported.sum()),
            int(np.count_nonzero(supported & (gap == 0))),
            int(gap[supported].min()))

W1, _ = weights(11)
W2, internal = weights(10)
single, double = {}, {}
for x in V:
    A = W1.copy()
    A[:, x] = 0
    single[x] = stats(A.sum(axis=1), A)
    for y in V:
        if x == y:
            continue
        B = W2.copy()
        B[:, x, :] = 0
        B[:, :, y] = 0
        both_cross = B.sum(axis=(1, 2))
        using = np.concatenate((B.sum(axis=2), B.sum(axis=1)), axis=1)
        for adjacent in (0, 1):
            double[x, y, adjacent] = stats(both_cross + adjacent * internal, using)

def candidates():
    yield 0, V
    for a, b in combinations(V, 2):
        p = list(V)
        p[a], p[b] = b, a
        yield 1, tuple(p)
    for a, b, c, d in combinations(V, 4):
        for u, v, w in ((b, c, d), (c, b, d), (d, b, c)):
            p = list(V)
            p[a], p[u] = u, a
            p[v], p[w] = w, v
            yield 2, tuple(p)

pairs = [(a, b, (adj[a] >> b) & 1) for a, b in combinations(V, 2)]
rows = defaultdict(list)
seen = set()
for kind, p in candidates():
    assert p not in seen and all(p[p[i]] == i for i in V)
    seen.add(p)
    for split, records in (
        ("1+11", [single[p[a]] for a in V]),
        ("2+10", [double[p[a], p[b], t] for a, b, t in pairs]),
    ):
        # Both orientations give the same statistics since p is its own inverse.
        rows[kind, split].append(
            [2 * sum(r[j] for r in records) for j in range(4)]
            + [min(r[4] for r in records)]
        )

print("transpositions split graphs halves matchable supported_edge_half_pairs "
      "forced_edge_half_pairs min_deletion_gap_among_supported")
for (kind, split), data in sorted(rows.items()):
    a = np.array(data, dtype=np.int64)
    print(kind, split, len(a), *a[:, :4].sum(axis=0).tolist(), int(a[:, 4].min()))
assert len(seen) == 1552

# For splits with >=3 vertices on each shore, a matching using e can
# isolate three cross edges including e, or e and an internal pair on
# each shore. On those six vertices, complete the forbidden partial
# matching to a permutation; the following is the worst rematching count.
Q = list(permutations(range(3)))
print("K3,3 minimum perfect matchings avoiding forbidden permutation and tested edge:",
      min(sum(all(r[i] != f[i] for i in range(3)) and r[u] != v for r in Q)
          for f in Q for u, v in product(range(3), repeat=2)))
```
