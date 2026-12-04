```python
from itertools import combinations
from math import comb, gcd

def mask(points):
    return sum(1 << x for x in points)

def rotate(x, t, n):
    return ((x << t) | (x >> (n - t))) & ((1 << n) - 1)

def find_clique(adj, need, pool):
    if need == 0:
        return ()
    if pool.bit_count() < need:
        return None

    # Color into independent classes. Each prefix uses at most bound[i] colors.
    rest = pool
    order, bound = [], []
    color = 0
    while rest:
        color += 1
        available = rest
        while available:
            bit = available & -available
            v = bit.bit_length() - 1
            rest ^= bit
            available &= ~(bit | adj[v])
            order.append(v)
            bound.append(color)

    for i in range(len(order) - 1, -1, -1):
        if bound[i] < need:
            break
        v = order[i]
        result = find_clique(adj, need - 1, pool & adj[v])
        if result is not None:
            return (v,) + result
        pool ^= 1 << v
    return None

def run(n, d):
    target = (1 << d) + 1
    assert min(n + 1, d * (d - 1) + 2) < target
    units = [u for u in range(n) if gcd(u, n) == 1]
    seen = set()
    classes = anchors = repeated = searched = winning_classes = 0
    max_cover = max_candidates = 0
    first = None

    for points in combinations(range(n), d):
        D = mask(points)
        if D in seen:
            continue
        orbit = {rotate(mask((u*x) % n for x in points), t, n)
                 for u in units for t in range(n)}
        assert orbit.isdisjoint(seen)
        seen.update(orbit)
        classes += 1

        # cover[X] records one shift per DISTINCT translated block containing X.
        shifts = [rotate(D, t, n) for t in range(n)]
        cover = {}
        for block in set(shifts):
            label = 1 << shifts.index(block)
            x = block
            while True:
                cover[x] = cover.get(x, 0) | label
                if x == 0:
                    break
                x = (x - 1) & block
        assert sum(bool(labels & 1) for labels in cover.values()) == 1 << d

        won = False
        for a in range(1, n // 2 + 1):
            e = 1 | (1 << a)
            ec = cover.get(e, 0)
            if not ec:
                continue
            anchors += 1
            multiplicity = ec.bit_count()
            max_cover = max(max_cover, multiplicity)
            candidates = [x for x in cover if cover[x] & ec]
            max_candidates = max(max_candidates, len(candidates))
            if multiplicity == 1:
                continue
            repeated += 1

            # Any hole in just one block forces the entire family into that
            # block's power set. Such a hole cannot occur in a strict winner.
            holes = sorted((x for x in candidates if cover[x].bit_count() >= 2),
                           key=lambda x: (-cover[x].bit_count(), x))
            if len(holes) < target:
                continue
            searched += 1
            adj = [sum(1 << j for j, y in enumerate(holes)
                       if x != y and cover[x] & cover[y]) for x in holes]
            i = holes.index(e)
            clique = find_clique(adj, target - 1, adj[i])
            if clique is None:
                continue

            won = True
            if first is None:
                H = sorted([e] + [holes[j] for j in clique])
                assert len(set(H)) == target
                rows = []
                for i, x in enumerate(H):
                    row = []
                    for y in H[i:]:
                        t = next(t for t, block in enumerate(shifts)
                                 if ((x | y) & ~block) == 0)
                        B_t = rotate(((1 << n) - 1) ^ D, t, n)
                        assert not ((x | y) & B_t)
                        row.append(t)
                    rows.append(row)
                first = (points, a, H, rows)
        winning_classes += won

    assert len(seen) == comb(n, d)
    print(dict(n=n, d=d, raw=len(seen), affine_classes=classes,
               feasible_anchors=anchors, repeated_anchors=repeated,
               max_distinct_blocks_per_anchor=max_cover,
               max_candidates_before_pruning=max_candidates,
               anchors_requiring_clique_search=searched,
               winning_classes=winning_classes), flush=True)
    if first is not None:
        points, a, H, rows = first
        print("WIN: n, D, anchor =", n, points, (0, a))
        print("hole masks (bit j denotes residue j):", H)
        print("shift rows, row i covers pairs (i,i) through (i,last):")
        for row in rows:
            print(*row)
    else:
        print("Exact maximum for every D in this row:", 1 << d, flush=True)

for n in (13, 14, 15, 21):
    for d in (4, 5):
        run(n, d)
```
