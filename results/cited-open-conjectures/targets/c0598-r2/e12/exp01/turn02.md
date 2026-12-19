```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import struct

job = Path("p6-order15-1lzh242x")
data = (job / "resistant-15").read_bytes()
_, _, _, count = struct.unpack_from("=4Q", data)
graphs = list(struct.iter_unpack("=15H", data[32:]))
assert len(graphs) == count == 5

def edgebit(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)

# A table of complete edge patterns, so both edges and nonedges are checked.
path6 = {sum(edgebit(i, j) for i, j in zip(p, p[1:]))
         for p in permutations(range(6))}
assert len(path6) == 360
last_patterns = defaultdict(set)
for p in path6:
    last_patterns[p & 1023].add(p >> 10)

def induced_code(a, vertices):
    return sum(edgebit(i, j) for j, v in enumerate(vertices)
               for i, u in enumerate(vertices[:j]) if a[v] & (1 << u))

def legal_footprints(a):
    assert not any(induced_code(a, b) in path6
                   for b in combinations(range(15), 6))
    live = [s for s in range(1, 1 << 15) if s.bit_count() <= 6]
    for k in (4, 5):
        # z is vertex 5 of the six-set. For k=4, g is vertex 4,
        # isolated among the first five and necessarily adjacent to z.
        for b in combinations(range(15), k):
            patterns = last_patterns[induced_code(a, b)]
            if k == 4:
                patterns = {p & 15 for p in patterns if p & 16}
            if not patterns:
                continue
            support = sum(1 << v for v in b)
            forbidden = {sum(1 << v for i, v in enumerate(b) if p & (1 << i))
                         for p in patterns}
            live = [s for s in live if (s & support) not in forbidden]
    return live

def solve(a, h, opening=None):
    # W_d(C) contains starts captured in at most d cop turns from C.
    n = len(a)
    full = (1 << h) - 1
    closed = [v | (1 << i) for i, v in enumerate(a)]
    moves = [[j for j in range(n) if m & (1 << j)] for m in closed]
    pairs = list(combinations_with_replacement(range(n), 2))
    index = {p: i for i, p in enumerate(pairs)}
    dst = [sorted({index[tuple(sorted((u, v)))] for u in moves[i] for v in moves[j]})
           for i, j in pairs]
    won = [(closed[i] | closed[j]) & full for i, j in pairs]

    @lru_cache(None)
    def all_replies_lose(mask):
        return sum(1 << r for r in range(h) if not (closed[r] & full & ~mask))

    depth = 1
    while True:
        if opening is not None and won[index[opening]] == full:
            return depth, 0
        pred = [all_replies_lose(m) for m in won]
        new = won.copy()
        for i, choices in enumerate(dst):
            for j in choices:
                new[i] |= pred[j]
                if new[i] == full:
                    break
        if new == won:
            return None, min((full ^ m).bit_count() for m in won)
        won = new
        depth += 1

totals = Counter()
for i, a in enumerate(graphs, 1):
    for v in range(15):
        assert a[v] < (1 << 15) and not a[v] & (1 << v) and a[v].bit_count() <= 5
        assert all(bool(a[v] & (1 << u)) == bool(a[u] & (1 << v)) for u in range(15))
    depth, min_safe = solve(a, 15)
    assert depth is None and min_safe >= 1
    hist = Counter()
    footprints = legal_footprints(a)
    for t in footprints:
        aug = [m | ((1 << 15) if t & (1 << j) else 0) for j, m in enumerate(a)]
        aug.extend((t | (1 << 16), 1 << 15))
        # One permanent guard plus both mobile cops start together at g.
        # Exiting H is always a loss on the following cop turn.
        turns, _ = solve(aug, 15, (16, 16))
        hist[turns] += 1
    totals.update(hist)
    print("H", i, "adjacency masks", *a, "min safe two-cop starts", min_safe,
          "legal footprints", len(footprints), "capture-turn histogram", dict(hist))
assert sum(totals.values()) == 41 and None not in totals
print("All three start at g; capture-turn histogram over every legal (H,T):", dict(totals))
```
