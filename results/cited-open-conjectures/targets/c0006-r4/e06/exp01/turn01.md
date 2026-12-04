```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb

N, ell = 28, 12
degree_cap = ell - 1

# In a left-first traversal of r edges, the last vertex has a fixed
# rank. Two edges of maximum traversal length r cannot share that
# endpoint: the farther edge's traversal extends along the nearer edge.
endpoint_caps = []
for r in range(1, ell - 1):
    t = r + 1
    traversal = [j // 2 if j % 2 == 0 else t - 1 - j // 2 for j in range(t)]
    rank = traversal[-1]
    endpoint_caps.append(len(range(rank, N - (t - 1 - rank))))
blue_cap = sum(endpoint_caps)
red_floor = comb(N, 2) - blue_cap
deficit_cap = N * degree_cap - 2 * red_floor
print("endpoint capacities, blue cap, red floor, degree deficit:",
      endpoint_caps, blue_cap, red_floor, deficit_cap)

# Delete h vertices of deficient degree. The remainder is nonbipartite
# since it has >22 vertices and alpha <= 11. Each vertex sees at most
# two vertices of a shortest odd cycle, so g*(11-h) <= 2*(28-h).
for h in range(deficit_cap + 1):
    assert N - h > 2 * degree_cap
    gs = [g for g in range(5, N - h + 1, 2)
          if g * (degree_cap - h) <= 2 * (N - h)]
    print("deleted, possible shortest odd cycle lengths:", h, gs)
    assert gs == [5]

# Enumerate profiles for arbitrary C5 anchors first. Type i sees
# anchors i-1 and i+1, and its size includes anchor i itself.
types = tuple((1 << ((i - 1) % 5)) | (1 << ((i + 1) % 5)) for i in range(5))
exception_masks = (0, 1, 2, 4, 8, 16)
profiles = Counter()
full = []
for e in range(4):
    for exc in combinations_with_replacement(exception_masks, e):
        missing = sum(2 - mask.bit_count() for mask in exc)
        # 56-missing incidences = 55 minus the five anchor deficits.
        qsum = 5 * degree_cap - (2 * N - missing)
        if not 0 <= qsum <= deficit_cap:
            continue
        for deficient in combinations_with_replacement(range(5), qsum):
            q = tuple(deficient.count(i) for i in range(5))
            b = tuple(degree_cap - q[i] - sum((m >> i) & 1 for m in exc)
                      for i in range(5))
            # b_j counts regular neighbours of anchor j. The neighbours
            # counted by b_(i-2) and b_(i+2) partition all types except i.
            s = tuple(N - e - b[(i - 2) % 5] - b[(i + 2) % 5] for i in range(5))
            if min(s) < 1 or sum(s) != N - e:
                continue
            assert all(s[(i-1) % 5] + s[(i+1) % 5] == b[i] for i in range(5))
            profiles[missing, e] += 1
            if not any(q):
                full.append((exc, s))
print("labelled profile counts (missing incidences, exceptions):", sorted(profiles.items()))
print("total profiles; profiles after choosing full-degree anchors:",
      sum(profiles.values()), len(full))

# Any avoiding graph admits full-degree anchors by the odd-cycle check.
# Their cyclic names are graph labels, not positions in the vertex order.
for exc, s in full:
    (mask,) = exc
    assert mask.bit_count() == 1
    # m_i counts red neighbours of the exception x in type i.
    # The anchor p_i's adjacency to x is fixed by mask; all its other
    # type members are free unless they share an anchor with x.
    ranges = []
    for i in range(5):
        lo = (mask >> i) & 1
        hi = lo + (0 if mask & types[i] else s[i] - 1)
        ranges.append(range(lo, hi + 1))

    regular_cap = sum(s[i] * s[(i+1) % 5] for i in range(5))
    counts = Counter()
    best_cap = -1
    for m in product(*ranges):
        counts["all"] += 1
        if sum(m) > degree_cap:
            counts["degree rejection"] += 1
            continue
        # Types i and i+2 share an anchor. Their non-neighbours of x,
        # together with x, are a blue clique in every vertex order.
        if any(1 + s[i] + s[(i+2) % 5] - m[i] - m[(i+2) % 5] >= ell
               for i in range(5)):
            counts["blue clique rejection"] += 1
            continue
        # Only consecutive types can have red edges. Every pair of
        # x-neighbours in consecutive types loses one such possible edge.
        # This is an upper bound; no compatible edge is prescribed red.
        lost = sum(m[i] * m[(i+1) % 5] for i in range(5))
        edge_cap = regular_cap - lost + sum(m)
        best_cap = max(best_cap, edge_cap)
        counts["edge rejection" if edge_cap < red_floor else "unresolved"] += 1
    print("singleton mask, type sizes, regular edge cap, best total cap, counts:",
          mask, s, regular_cap, best_cap, dict(counts))
    assert counts["unresolved"] == 0 and best_cap < red_floor
```
