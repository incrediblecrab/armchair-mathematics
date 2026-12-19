```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random

import numpy as np
from scipy.optimize import linear_sum_assignment

n = 12
V = range(n)
full = (1 << n) - 1
columns = list(combinations(range(4), 2)) + list(combinations(range(4), 3)) + [(0, 1), (2, 3)]
seed_rows = tuple(sum(1 << j for j, labels in enumerate(columns) if i // 3 in labels) for i in V)
edges = [(i, j) for i in V for j in V if seed_rows[i] >> j & 1]
pc = np.array([s.bit_count() for s in range(full + 1)], dtype=np.uint8)
eligible = np.flatnonzero((pc > 0) & (pc <= 8))
unique_status = Counter()
unique_scores = Counter()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

@lru_cache(None)
def scan(rows):
    nb = np.zeros(full + 1, dtype=np.uint16)
    for i, row in enumerate(rows):
        b = 1 << i
        nb[b:2*b] = nb[:b] | row
    sizes = pc[nb[eligible]]
    need = pc[eligible] + 4
    assert np.all(sizes >= need)
    tight = eligible[sizes == need]
    if rows == seed_rows:
        print("seed tight sets by size:", sorted(Counter(map(int, pc[tight])).items()))

    removable = []
    for i, row in enumerate(rows):
        b = 1 << i
        t = tight[(tight & b) != 0]
        essential = int(np.bitwise_or.reduce(nb[t] ^ nb[t ^ b], initial=0))
        removable.append(row & ~essential)
    removable = tuple(removable)

    used = 0
    for f in removable:
        if f.bit_count() > 1 or f & used:
            unique_status["forced-edge conflict"] += 1
            return removable, None, None
        used |= f

    cd = [sum((r >> j) & 1 for r in rows) for j in V]
    cost = np.full((n, n), 32, dtype=np.int16)
    for i, r in enumerate(rows):
        for j in bits(removable[i] or r):
            cost[i, j] = int(r.bit_count() == cd[j] == 5)
    ii, jj = linear_sum_assignment(cost)
    if np.any(cost[ii, jj] == 32):
        unique_status["forced edges cannot extend"] += 1
        return removable, None, None
    M = tuple(map(int, jj[np.argsort(ii)]))
    score = int(cost[ii, jj].sum())
    unique_status["feasible"] += 1
    unique_scores[score] += 1
    return removable, score, M

run_minima = Counter()
visits = 0
best_key = (n + 1, 0)
for seed in range(128):
    order = edges.copy()
    Random(seed).shuffle(order)
    rows = seed_rows
    step = 0
    run_min = n + 1
    pos = 0
    while True:
        rem, score, M = scan(rows)
        visits += 1
        if M is not None:
            run_min = min(run_min, score)
            key = (score, -sum(f.bit_count() for f in rem))
            if key < best_key:
                best_key = key
                best = (seed, step, rows, rem, M)
        while pos < len(order):
            i, j = order[pos]
            pos += 1
            if rem[i] & (1 << j):
                rows = rows[:i] + (rows[i] ^ (1 << j),) + rows[i+1:]
                step += 1
                break
        else:
            assert not any(rem) and M is not None
            break
    run_minima[run_min] += 1

print("orders, state visits, distinct labeled states:", 128, visits, scan.cache_info().currsize)
print("distinct state status:", dict(unique_status))
print("optimum (4,4) counts over distinct feasible states:", sorted(unique_scores.items()))
print("best (4,4) count per order:", sorted(run_minima.items()))

seed, step, rows, rem, M = best
out = tuple(sum(1 << v for v in V if v != u and rows[u] & (1 << M[v])) for u in V)
ind = tuple(sum((out[u] >> v) & 1 for u in V) for v in V)
both = [u for u in V if out[u].bit_count() == ind[u] == 4]
assert len(both) == best_key[0]
print("best seed, successful deletions, forced edges:", seed, step, -best_key[1])
print("column labels:", columns)
print("bipartite row masks:", rows)
print("forced (row,column) edges:", [(i,j) for i in V for j in bits(rem[i])])
print("matching columns in row order:", M)
print("digraph out-neighbor masks:", out)
print("(indegree,outdegree) in vertex order:", [(ind[i], out[i].bit_count()) for i in V])
print("(4,4) vertices:", both)

def reach(adj, u, deleted):
    seen = 1 << u
    todo = seen
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & ~(deleted | seen)
        todo |= new
        seen |= new
    return seen

cuts = [sum(1 << x for x in s) for k in range(4) for s in combinations(V, k)]
for s in cuts:
    live = full ^ s
    assert all(reach(out, u, s) == live for u in bits(live))
print("strong vertex-deletion checks passed by |S|:", sorted(Counter(s.bit_count() for s in cuts).items()))

witness = []
for u in V:
    row = []
    for v in bits(out[u]):
        adj = list(out)
        adj[u] ^= 1 << v
        s = next(s for s in cuts if not (s & ((1 << u) | (1 << v)))
                 and not (reach(adj, u, s) & (1 << v)))
        row.append(s)
    witness.append(row)
print("critical arcs certified:", sum(map(len, witness)))
print("separator masks by tail, then by increasing head:", witness)
```
