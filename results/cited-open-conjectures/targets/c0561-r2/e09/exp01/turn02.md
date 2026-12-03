```python
from itertools import product, combinations_with_replacement
from collections import Counter

def grid(cap):
    return list(product(*(range(v + 1) for v in cap)))

def rank(cap, d):
    return sum(sum(f) == d for f in grid(cap))

def base_census(cap):
    F = grid(cap)
    D = (sum(cap) - 3) // 2
    k = rank(cap, D) + 1
    later = []
    for i, f in enumerate(F):
        later.append(sum(1 << j for j, g in enumerate(F) if j > i
                         and any(x < y for x, y in zip(f, g))
                         and any(x > y for x, y in zip(f, g))))
    probes = []
    for p in F:
        if sum(p) == D + 1:
            probes.append([
                sum(1 << j for j, f in enumerate(F)
                    if all(ti <= fi <= ti + ai - pi
                           for ti, fi, ai, pi in zip(t, f, cap, p)))
                for t in grid(p)
            ])
    hist = Counter()
    def visit(available, selected, need):
        if not need:
            h = sum(all(selected & box for box in traces) for traces in probes)
            hist[h] += 1
            return
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            visit(available & later[bit.bit_length() - 1], selected | bit, need - 1)
    visit((1 << len(F)) - 1, 0, k)
    return k, hist

bases = set()
for cap in combinations_with_replacement(range(4), 3):
    N = sum(cap)
    if N < 3 or N % 2 == 0:
        continue
    D = (N - 3) // 2
    if cap[-1] >= D + 3:
        continue
    k, hist = base_census(cap)
    print("base", cap, "target", k, "antichains", sum(hist.values()),
          "histogram {number of shattered probes: count}", dict(sorted(hist.items())))
    assert hist and hist[0] == 0
    bases.add(cap)

# Check the perimeter reduction on every sorted grid through total capacity 15.
def reduce(cap):
    path = [cap]
    while True:
        a, b, c = cap
        D = (a + b + c - 3) // 2
        if c >= D + 3:
            assert rank(cap, D) == (a + 1) * (b + 1)
            return "projection", path
        if c <= 3:
            assert cap in bases
            return "base", path
        assert b >= 2 and b + c - a >= 5 and D >= 2
        L = [(y, 0) for y in range(b + 1)] + [(b, z) for z in range(1, c + 1)]
        H = [(0, z) for z in range(1, c + 1)] + [(y, c) for y in range(1, b)]
        boundary = {(y, z) for y, z in grid((b, c)) if y in (0, b) or z in (0, c)}
        assert set(L).isdisjoint(H) and set(L + H) == boundary
        for chain in (L, H):
            assert all(y <= yy and z <= zz for (y, z), (yy, zz) in zip(chain, chain[1:]))
            assert all(sum(x + y + z == D for y, z in chain) == 1 for x in range(a + 1))
        inner = tuple(sorted((a, b - 2, c - 2)))
        assert rank(cap, D) == 2 * (a + 1) + rank(inner, D - 2)
        cap = inner
        path.append(cap)

ends = Counter()
for cap in combinations_with_replacement(range(16), 3):
    if 3 <= sum(cap) <= 15 and sum(cap) % 2:
        end, path = reduce(cap)
        ends[end] += 1
        if cap in ((3, 6, 6), (4, 5, 6), (5, 5, 5)):
            print("parent reduction", path, "ends at", end)
print("checked reductions through total 15:", dict(ends))
```
