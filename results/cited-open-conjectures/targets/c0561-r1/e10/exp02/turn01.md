```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

P = (0b000, 0b100, 0b110, 0b111)
assignments = [(a, b) for a in P for b in range(8) if b not in P]
costs = {}
for a, b in assignments:
    c = [0 if x == a else 3 if x == b else 1 if x in P else 2 for x in range(8)]
    costs[a, b] = c
    for s in range(8):
        trace_cost = {}
        for x in range(8):
            t = x & s
            trace_cost[t] = min(trace_cost.get(t, 4), c[x])
        assert max(trace_cost.values()) >= s.bit_count()

def solve(A, B):
    # The high three bits of u use assignment A; the low three use B.
    profiles = [(u, k) for u in range(64)
                for k in range(8 - costs[A][u >> 3] - costs[B][u & 7])]
    u, k = np.array(profiles).T
    w = np.array([comb(11, int(j)) for j in k], dtype=np.int64)
    n, W = len(w), int(w.sum())
    assert W == sum(comb(17, j) for j in range(8))
    lt = ((u[:, None] & u) == u[:, None]) & (k[:, None] <= k)
    np.fill_diagonal(lt, False)
    i, j = np.nonzero(lt)
    s, t = 2*n, 2*n+1
    cap = csr_matrix((np.r_[w, np.full(len(i), W+1), w],
                      (np.r_[np.full(n, s), i, n+np.arange(n)],
                       np.r_[np.arange(n), n+j, np.full(n, t)])),
                     shape=(t+1, t+1))
    f = maximum_flow(cap, s, t)

    # Independently check the integral links: matching incoming and outgoing
    # links at w[p] copies of each p gives W-sum(links) covering chains.
    links = f.flow[:n, n:2*n].tocoo()
    assert np.issubdtype(links.dtype, np.integer)
    assert np.all(links.data >= 0) and np.all(lt[links.row[links.data > 0],
                                                  links.col[links.data > 0]])
    assert np.all(np.asarray(links.sum(axis=0)).ravel() <= w)
    assert np.all(np.asarray(links.sum(axis=1)).ravel() <= w)
    width = W - int(links.sum())
    assert width == W - int(f.flow_value)

    residual = (cap - f.flow).tocsr()
    residual.eliminate_zeros()
    reached = np.zeros(t+1, dtype=bool)
    reached[breadth_first_order(residual, s, directed=True,
                                return_predecessors=False)] = True
    I = np.flatnonzero(reached[:n] & ~reached[n:2*n])
    assert not lt[np.ix_(I, I)].any() and int(w[I].sum()) == width

    layers = Counter()
    for (x, j), v in zip(profiles, w):
        layers[x.bit_count()+j] += int(v)
    return width, max(layers.values()), [profiles[int(i)] for i in I]

def label(A):
    return tuple(format(x, "03b") for x in A)

results = []
best = -1
for A, B in combinations_with_replacement(assignments, 2):
    width, layer, selected = solve(A, B)
    results.append((width, layer, A, B))
    if width > best:
        best, bestA, bestB, witness = width, A, B, selected

assert len(results) == 136
hist = Counter(r[0] for r in results)
print("cases, minimum, maximum, conjectured bound:",
      len(results), min(hist), best, comb(17, 7))
print("highest distinct widths with multiplicities:", sorted(hist.items(), reverse=True)[:10])
print("maximizers (each assignment is (cost-0 word, cost-3 word)):",
      [(label(A), label(B)) for width, _, A, B in results if width == best])
print("cases beating their own largest cardinality layer; largest gain:",
      sum(width > layer for width, layer, _, _ in results),
      max(width-layer for width, layer, _, _ in results))
ks = dict(witness)
print("first maximizer's antichain: k for six-bit words 0..63, -1 means absent:",
      [ks.get(u, -1) for u in range(64)])
rank_counts = Counter()
for u, k in witness:
    rank_counts[u.bit_count()+k] += comb(11, k)
print("lifted antichain size by cardinality:", sorted(rank_counts.items()))

# Compute shattering directly for this explicit antichain. For q tested
# ordinary coordinates, every trace of ordinary size j is interchangeable.
sh = [0]*18
for s in range(64):
    for q in range(12):
        traces = {(u & s, j) for u, k in witness
                  for j in range(max(0, k-(11-q)), min(k, q)+1)}
        if len(traces) == (1 << s.bit_count())*(q+1):
            sh[s.bit_count()+q] += comb(11, q)
print("shattered-set counts by size 0..17:", sh)
assert sum(rank_counts.values()) == best and not any(sh[8:])
```
