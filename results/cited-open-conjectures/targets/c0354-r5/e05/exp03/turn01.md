```python
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod
import networkx as nx

A = list(combinations_with_replacement(range(4), 4))
T = [(a, b) for a in A for b in range(13)]
W = [
    comb(12, b) * (24 // prod(factorial(a.count(j)) for j in range(4)))
    * prod(comb(3, j) for j in a)
    for a, b in T
]
assert len(T) == 455 and sum(W) == 2**24

def factor(m):
    s = m - m % 2
    return 2**(m-s) * sum(comb(s, j) for j in range((s-2)//2 + 1))

splits = {m: factor(m)*factor(24-m) for m in range(2, 23)}
benchmark = max(splits.values())
print("Best product:", benchmark, "splits:", [m for m in splits if splits[m] == benchmark])

ix = {}
for a in A:
    for c in A:
        def overlap(d):
            return sum(max(0, x+y-3) for x, y in zip(a, d))
        ix[a, c] = overlap(c[::-1])
        assert ix[a, c] == min(overlap(d) for d in set(permutations(c)))

def compatible(t, u):
    (a, b), (c, d) = t, u
    i = ix[a, c] + max(0, b+d-12)
    return i >= 2 and 24-sum(a)-sum(c)-b-d+i >= 2

ok = [[compatible(t, u) for u in T] for t in T]
V = [v for v in range(len(T)) if ok[v][v]]
seed = [T.index(((0, 2, 2, 2), b)) for b in range(13)]
L = [v for v in V if sum(T[v][0]) <= 5 and T[v][1] >= 7]
H = [v for v in V if sum(T[v][0]) >= 7 and T[v][1] <= 5]
other = set(V) - set(L+H+seed)
for group in [L, H, seed]:
    assert all(ok[v][u] for v in group for u in group)
assert all(not ok[v][s] for v in other for s in seed)
print("Self-compatible; low, high, seed, incompatible with every seed:",
      len(V), len(L), len(H), len(seed), len(other))
print("Other traces:", sorted({T[v][0] for v in other}))

# For each nonseed vertex, the seed ranks it accepts form an interval.
# Hence a maximum containing seed ranks lo and hi can include every rank between.
for v in L+H:
    ranks = [b for b, s in enumerate(seed) if ok[v][s]]
    assert not ranks or ranks == list(range(ranks[0], ranks[-1]+1))

conflicts = [(v, u) for v in L for u in H if not ok[v][u]]
src, sink, inf = -1, -2, 2**24+1
results = {}
for lo in range(13):
    for hi in range(lo, 13):
        S = seed[lo:hi+1]
        left = {v for v in L if all(ok[v][s] for s in S)}
        right = {u for u in H if all(ok[u][s] for s in S)}
        G = nx.DiGraph()
        G.add_nodes_from((src, sink))
        for v in sorted(left):
            G.add_edge(src, v, capacity=W[v])
        for u in sorted(right):
            G.add_edge(u, sink, capacity=W[u])
        edges = [(v, u) for v, u in conflicts if v in left and u in right]
        for v, u in edges:
            G.add_edge(v, u, capacity=inf)
        R = nx.algorithms.flow.preflow_push(G, src, sink)
        f = R.graph["flow_value"]

        # Integer upper certificate: every conflict edge loses an endpoint,
        # and the edge charges never charge any endpoint more than its weight.
        charge = {v: 0 for v in left | right}
        total = 0
        for v, u in edges:
            z = R[v][u]["flow"]
            assert isinstance(z, int) and z >= 0
            charge[v] += z
            charge[u] += z
            total += z
        assert total == f and all(charge[v] <= W[v] for v in charge)

        reach = {src}
        todo = [src]
        while todo:
            v = todo.pop()
            for u, e in R[v].items():
                if u not in reach and e["flow"] < e["capacity"]:
                    reach.add(u)
                    todo.append(u)
        assert sink not in reach
        chosen = set(S) | (left & reach) | (right - reach)
        assert all(ok[v][u] for v in chosen for u in chosen)
        parts = tuple(sum(W[v] for v in g) for g in (S, left, right))
        size = sum(W[v] for v in chosen)
        assert size == sum(parts)-total
        results[lo, hi] = (size, parts, total, chosen)

assert len(results) == 91
for lo in range(13):
    print("lo", lo, "optima for hi=lo,...,12:",
          [results[lo, hi][0] for hi in range(lo, 13)])
forced = [max(v[0] for (lo, hi), v in results.items() if lo <= b <= hi)
          for b in range(13)]
print("Exact optima forcing each individual rank:", forced)
best = max(forced)
winners = [k for k, v in results.items() if v[0] == best]
print("Best:", best, "signed gain:", best-benchmark, "winning intervals:", winners)
size, parts, flow, chosen = results[winners[0]]
print("First winner: weights (seed, eligible low, eligible high), deletion:", parts, flow)
print("Rebuild first winner: sorted triple trace -> allowed Y ranks")
for a in A:
    bs = sorted(T[v][1] for v in chosen if T[v][0] == a)
    if bs:
        print("".join(map(str, a)), bs)
```
