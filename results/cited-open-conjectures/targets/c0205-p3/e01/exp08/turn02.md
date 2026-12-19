```python
from itertools import product, combinations

# Independent all-length check: keep all 81 cell labels, with no pruning
# based on an assumed distribution of L and R around the ring.
def power_arcs(cells, close):
    layers = [tuple(4*i+j for j in block)
              for i in range(cells) for block in ((0,), (1, 2), (3,))]
    return {(u, v) for i, layer in enumerate(layers) for d in (1, 2, 3)
            if close or i+d < len(layers)
            for u in layer for v in layers[(i+d) % len(layers)] if u != v}

def crossing_is_matching(labels, arcs):
    used = 0
    for u, v in arcs:
        if labels[u] == 'L' and labels[v] == 'R':
            ends = (1 << u) | (1 << v)
            if ends & used:
                return False
            used |= ends
    return True

words = list(product('LSR', repeat=4))
cost = [w.count('S') for w in words]
flag = [int('L' in w) + 2*int('R' in w) for w in words]
strip = power_arcs(2, False)
T = [{j for j, y in enumerate(words) if crossing_is_matching(x+y, strip)}
     for x in words]
print("cell states, allowed ordered transitions:", len(words), sum(map(len, T)))

# Q at length n is exactly the set of attainable
# (first label, last label, total S, union of color flags).
# Each crossing tail's outgoing arcs are checked within its cell and the
# next one; each crossing head's incoming arcs within its cell and the
# previous one. Closing therefore checks every possible endpoint conflict.
Q = frozenset((i, i, cost[i], flag[i]) for i in range(81) if cost[i] <= 2)
seen = {}
n = 1
while Q not in seen:
    seen[Q] = n
    if n >= 2:
        accepted = sum(f == 3 and a in T[b] for a, b, s, f in Q)
        print("cells, attainable tuples, accepting tuples:", n, len(Q), accepted)
    Q = frozenset((a, c, s+cost[c], f | flag[c])
                  for a, b, s, f in Q for c in T[b] if s+cost[c] <= 2)
    n += 1
print("identical attainable sets at lengths:", seen[Q], n)

# Direct enumeration on actual finite digraphs, without the transfer test.
for cells in (2, 3):
    A = power_arcs(cells, True)
    V = range(4*cells)
    tested = passes = 0
    for s in range(3):
        for S in combinations(V, s):
            rest = [v for v in V if v not in S]
            labels = ['S'] * len(V)
            for mask in range(1, (1 << len(rest))-1):
                for i, v in enumerate(rest):
                    labels[v] = 'L' if mask >> i & 1 else 'R'
                tested += 1
                passes += crossing_is_matching(labels, A)
    print("direct check: cells, arcs, labelings, matching crossings:",
          cells, len(A), tested, passes)
print("simple one-cell power:", sorted(power_arcs(1, True)))
```
