```python
from collections import Counter
from itertools import combinations
from random import Random

def cuts(n):
    bits = [1 << i for i in range(n)]
    return [0] + bits + [a | b for a, b in combinations(bits, 2)]

def reach(rows, live, root):
    seen = todo = root
    while todo and seen != live:
        b = todo & -todo
        new = rows[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def blocker(out, inc, u, v, full, deletions):
    # The arc u->v is already absent. Any blocker must remove all 2-step bypasses.
    a, b = 1 << u, 1 << v
    if out[u].bit_count() <= 2:
        return out[u]
    if inc[v].bit_count() <= 2:
        return inc[v]
    common = out[u] & inc[v]
    if common.bit_count() >= 3:
        return None
    for s in deletions:
        if not (s & (a | b) or common & ~s):
            if not (reach(out, full ^ s, a) & b):
                return s
    return None

def seed(n, order, deletions):
    full = (1 << n) - 1
    out = [full ^ (1 << u) for u in range(n)]
    inc = out.copy()
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    Random(order).shuffle(arcs)
    for u, v in arcs:
        a, b = 1 << u, 1 << v
        out[u] ^= b
        inc[v] ^= a
        if blocker(out, inc, u, v, full, deletions) is not None:
            out[u] |= b
            inc[v] |= a

    # Check every intact deletion and validate a failing deletion for every retained arc.
    for s in deletions:
        live = full ^ s
        root = live & -live
        assert reach(out, live, root) == reach(inc, live, root) == live
    for u, v in arcs:
        a, b = 1 << u, 1 << v
        if out[u] & b:
            out[u] ^= b
            inc[v] ^= a
            s = blocker(out, inc, u, v, full, deletions)
            assert s is not None and s.bit_count() <= 2 and not s & (a | b)
            assert not reach(out, full ^ s, a) & b
            out[u] |= b
            inc[v] |= a
    joints = sum(r.bit_count() == c.bit_count() == 3 for r, c in zip(out, inc))
    eligible = [z for z in range(n) if not any(
        (out[i] & ~(1 << z)).bit_count() == (inc[i] & ~(1 << z)).bit_count() == 2
        for i in range(n) if i != z)]
    return joints, out, eligible

for n in (15, 17):
    deletions = cuts(n)
    seeds = [seed(n, i, deletions) for i in range(32)]
    hist = Counter(j for j, _, _ in seeds)
    best = min(hist)
    print("ORDER", n, "intact checks per seed", len(deletions),
          "joint histogram", sorted(hist.items()), "minimum", best)
    for i, (j, rows, eligible) in enumerate(seeds):
        if j == best:
            print("WINNER", n, i, "joints", j, "eligible z", eligible, "row masks", rows)
```
