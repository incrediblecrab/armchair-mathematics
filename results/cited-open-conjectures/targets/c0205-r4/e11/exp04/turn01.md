```python
from collections import Counter, deque
from itertools import combinations, permutations

seed = (164, 305, 168, 338, 329, 196, 148, 38, 11)
base = [(u, v) for u, m in enumerate(seed) for v in range(9) if m >> v & 1]
V = range(18)
ports = (0, 6, 8)
deletions = [S for k in range(3) for S in combinations(V, k)]
assert len(base) == 30 and len(deletions) == 172

# Bit i represents a reachability computation in D - deletions[i].
live = [sum(1 << i for i, S in enumerate(deletions) if v not in S) for v in V]
pairs = sum(1 << i for i, S in enumerate(deletions) if len(S) == 2)
roots = [0] * 18
for i, S in enumerate(deletions):
    roots[next(v for v in V if v not in S)] |= 1 << i

def flood(adj, initial):
    seen = initial.copy()
    queued = [bool(m) for m in seen]
    todo = deque(v for v in V if queued[v])
    while todo:
        u = todo.popleft()
        queued[u] = False
        for v in adj[u]:
            new = (seen[u] & live[v]) | seen[v]
            if new != seen[v]:
                seen[v] = new
                if not queued[v]:
                    queued[v] = True
                    todo.append(v)
    return seen

def shore(adj, u, S, e):
    reached = {u}
    todo = [u]
    while todo:
        a = todo.pop()
        for b in adj[a]:
            if b not in reached and b not in S and (a, b) != e:
                reached.add(b)
                todo.append(b)
    return tuple(sorted(reached))

stages = Counter()
miss_hist = Counter()
repair_miss_hist = Counter()
best = None
positive = None

for twists in combinations(base, 2):
    lift = {(u + 9*s, v + 9*(s ^ int((u, v) in twists)))
            for u, v in base for s in (0, 1)}
    assert len(lift) == 60
    for perm in permutations(ports):
        for direction in range(1, 7):
            repair = tuple((u, v+9) if direction >> j & 1 else (v+9, u)
                           for j, (u, v) in enumerate(zip(ports, perm)))
            stages["enumerated"] += 1
            A = lift.union(repair)
            if len(A) != 63 or any(u == v for u, v in A):
                continue
            stages["simple"] += 1
            out = [[] for _ in V]
            inc = [[] for _ in V]
            for u, v in sorted(A):
                out[u].append(v)
                inc[v].append(u)
            if any(min(len(out[v]), len(inc[v])) < 3 or
                   (len(out[v]), len(inc[v])) == (3, 3) for v in V):
                continue
            stages["degree_valid"] += 1
            forward, backward = flood(out, roots), flood(inc, roots)
            if forward != live or backward != live:
                continue
            stages["strong3"] += 1

            heavy = sorted((u, v) for u, v in A if len(out[u]) > 3 and len(inc[v]) > 3)
            witnesses = {}
            dispensable = []
            for u, v in heavy:
                eligible = pairs & live[u] & live[v]
                initial = [0] * 18
                initial[u] = eligible
                row = out[u]
                out[u] = [w for w in row if w != v]
                unreachable = eligible & ~flood(out, initial)[v]
                out[u] = row
                if unreachable:
                    i = (unreachable & -unreachable).bit_length() - 1
                    witnesses[u, v] = deletions[i]
                else:
                    dispensable.append((u, v))

            miss = len(dispensable)
            miss_hist[miss] += 1
            repair_miss_hist[len(set(repair).intersection(dispensable))] += 1
            if best is None or miss < best[0]:
                best = (miss, twists, repair, len(heavy), dispensable)
            if not miss:
                stages["all_heavy_critical"] += 1
                if positive is None:
                    cert = []
                    for (u, v), S in witnesses.items():
                        X = shore(out, u, S, (u, v))
                        Y = set(V).difference(S, X)
                        assert v in Y and {(a, b) for a in X for b in out[a] if b in Y} == {(u, v)}
                        cert.append(((u, v), S, X))
                    positive = (twists, repair, [sum(1 << v for v in row) for row in out], cert)

assert stages["enumerated"] == 15660
assert sum(miss_hist.values()) == stages["strong3"]
print("stages:", [(key, stages[key]) for key in
      ("enumerated", "simple", "degree_valid", "strong3", "all_heavy_critical")])
print("dispensable heavy arcs -> assignments:", sorted(miss_hist.items()))
print("dispensable repair arcs -> assignments:", sorted(repair_miss_hist.items()))
print("best (misses, twists, repair, heavy count, dispensable arcs):", best)
print("first positive (twists, repair, outgoing masks, heavy (arc,S,X) witnesses):", positive)
```
