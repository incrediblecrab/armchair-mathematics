```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

def pair(a, b):
    return frozenset((a, b))

print("t  |V|  min_safe_starts  min_safe_replies  P2..P6_counts_from_12,34")
for t in range(7, 13):
    V = [pair(a, b) for a, b in combinations(range(1, t + 1), 2)]
    N = {v: {w for w in V if v.isdisjoint(w)} for v in V}
    assert all(v in N[u] or N[u] & N[v] for u, v in combinations(V, 2))

    guards = (pair(1, 2), pair(3, 4), pair(5, 6))
    assert set(guards).union(*(N[g] for g in guards)) == set(V)

    # By relabeling, the old robber pair can be fixed at 12. From a
    # safe position neither cop can land there, even when passing is legal.
    r = pair(1, 2)
    starts, replies = Counter(), Counter()
    for a, b in combinations_with_replacement(V, 2):
        safe = set(V) - {a, b} - N[a] - N[b]
        starts[len(safe)] += 1
        if r not in (a, b):
            replies[len(safe & N[r])] += 1  # insist on a move, not a pass
    assert min(starts) > 0 and min(replies) > 0

    # Every ordered edge is equivalent to 12,34. Count only induced extensions.
    counts = Counter()
    def extend(path):
        counts[len(path)] += 1
        if len(path) < 6:
            for w in N[path[-1]]:
                if w not in path and all(w not in N[v] for v in path[:-1]):
                    extend(path + (w,))
    extend(guards[:2])
    witness = (*guards[:2], pair(1, 5), pair(2, 3), pair(1, 4))
    assert all((witness[j] in N[witness[i]]) == (j == i + 1)
               for i, j in combinations(range(5), 2))
    print(t, len(V), min(starts), min(replies), [counts[i] for i in range(2, 7)])

    if t == 7:
        print("  initial placements by number of safe starts:", sorted(starts.items()))
        print("  new placements by number of safe replies:", sorted(replies.items()))
        a, b = guards[:2]
        residual = set(V) - {a, b} - N[a] - N[b]
        edges = sorted(tuple(sorted((tuple(sorted(u)), tuple(sorted(v)))))
                       for u, v in combinations(residual, 2) if v in N[u])
        print("  residual behind stationary cops 12,34:", len(residual), "vertices; edges:", edges)

# These are universal cutoffs, not just sample sizes: an old robber pair
# and two new cop pairs use at most six symbols, so embed them in a 7-set
# for a safe reply. Any putative induced P6 uses at most twelve symbols.
```
