```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

def mask(points):
    return sum(1 << x for x in set(points))

def rotate(m, t, n):
    return ((m << t) & ((1 << n) - 1)) | (m >> (n - t))

def blocks(m, n):
    return [rotate(m, t, n) for t in range(n)]

@cache
def affine_type(m, n):
    pts = [x for x in range(n) if m >> x & 1]
    return min(min(blocks(mask(u*x % n for x in pts), n))
               for u in range(1, n) if gcd(u, n) == 1)

def shapes(n, a, b, c):
    return tuple(mask((x + sign*y) % n for x in (0, 1, a) for y in (0, b, c))
                 for sign in (1, -1))

def triple(m, n, s, t):
    return (m & rotate(m, s % n, n) & rotate(m, t % n, n)).bit_count()

p, q = shapes(32, 3, 4, 10)
control = (triple(p, 32, -4, -10), triple(q, 32, -4, -10))
assert control == (3, 1) and affine_type(p, 32) != affine_type(q, 32)
print("control:", control)

ranked = []
for n in (32, 35):
    counts = Counter()
    reps = {}
    for a in range(3, 10):
        for b, c in combinations(range(1, n), 2):
            counts["parameters"] += 1
            p, q = shapes(n, a, b, c)
            assert p.bit_count() == q.bit_count() or max(p.bit_count(), q.bit_count()) < 9
            if p.bit_count() != 9:
                continue
            counts["nine"] += 1
            k, l = affine_type(p, n), affine_type(q, n)
            if k == l:
                continue
            counts["inequivalent"] += 1
            key = tuple(sorted((k, l)))
            bp, bq = blocks(p, n), blocks(q, n)
            assert all((p & x).bit_count() == (q & y).bit_count() for x, y in zip(bp, bq))
            best, multiplicity, witness = -1, 0, None
            for s in range(1, n-1):
                x, y = p & bp[s], q & bq[s]
                for t in range(s+1, n):
                    i, j = (x & bp[t]).bit_count(), (y & bq[t]).bit_count()
                    gap = abs(i - j)
                    if gap > best:
                        best, multiplicity, witness = gap, 1, (s, t, i, j)
                    elif gap == best:
                        multiplicity += 1
            # Keep the best alignment for each unordered pair of affine types.
            row = (-best, -multiplicity, n, a, b, c, witness)
            if key not in reps or row < reps[key]:
                reps[key] = row
    ranked.extend(reps.values())
    print(n, dict(counts), "distinct pairs by maximum gap:",
          sorted(Counter(-r[0] for r in reps.values()).items()))

def peel(m, n):
    placements = {}
    for t, block in enumerate(blocks(m, n)):
        h = block
        while True:
            placements[h] = placements.get(h, 0) | (1 << t)
            if not h:
                break
            h = (h-1) & block
    weights = Counter(placements.values())
    assert all(sum(w for z, w in weights.items() if z >> t & 1) == 512
               for t in range(n))
    active = {z: w for z, w in weights.items() if z.bit_count() > 1}
    rounds = []
    while active:
        closed = {z: sum(w for y, w in active.items() if y & z) for z in active}
        rounds.append((len(active), sum(active.values()), max(closed.values())))
        keep = {z: w for z, w in active.items() if closed[z] >= 513}
        if len(keep) == len(active):
            break
        active = keep
    return len(placements), weights.get(1, 0), rounds, len(active)

print("Ranking: gap descending, number of maximizing 0<s<t descending, then parameters ascending.")
print("Peeling: distinct holes, private holes at shift 0, rounds (classes, holes, max closed weight), surviving classes.")
for ng, nm, n, a, b, c, witness in sorted(ranked)[:6]:
    print("PAIR", (n, a, b, c), "gap", -ng, "multiplicity", -nm,
          "(s,t,triple+,triple-)", witness, flush=True)
    for sign, m in zip("+-", shapes(n, a, b, c)):
        print(sign, peel(m, n), flush=True)
```
