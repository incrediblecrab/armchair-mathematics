```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt

# Exhaust the closest regime, j=1, separating genuine multi-hub sets
# from sets in which one vertex meets every chord.
def exhaust(k):
    n = 2 * k
    # Code 2*v+b denotes {v, v+2+b mod n}, b in {0,1}.
    def ends(e):
        v, b = divmod(e, 2)
        return v, (v + 2 + b) % n

    def rotate(C, shift):
        return tuple(sorted((e - 2 * shift) % (2 * n) for e in C))

    def canonical(C):
        # A least rotation must have a chord starting at vertex 0.
        return min(rotate(C, e // 2) for e in C)

    row = (1 << n) - 1
    matrix = (1 << (n * n)) - 1
    last = n * (n - 1)
    diagonal = sum(1 << (v * n + v) for v in range(n))
    masks = [row << (v * n) for v in range(n)]

    def passes(C):
        moves = []
        for e in C:
            v, w = sorted(ends(e))
            moves.append((masks[v], masks[w], (w - v) * n))
        balls = diagonal
        for _ in range(k - 2):
            old = balls
            balls = (old | ((old << n) & matrix) | (old >> last)
                     | (old >> n) | ((old & row) << last))
            for lower, upper, shift in moves:
                balls |= ((old & lower) << shift) | ((old & upper) >> shift)
        # OR the missing rows: every source must still miss a destination.
        missing = matrix ^ balls
        step = 1
        while step < n:
            missing |= missing >> (step * n)
            step *= 2
        return missing & row == row

    cycle = [(v, (v + 1) % n) for v in range(n)]

    def stats(C):
        edges = cycle + [ends(e) for e in C]
        deg = Counter(x for edge in edges for x in edge)
        assert max(deg.values()) <= 4
        pairs = Counter(tuple(sorted((deg[v], deg[w]))) for v, w in edges)
        # 12R = a + b*sqrt(2) + c*sqrt(3) + d*sqrt(6).
        coeff = (6*pairs[2,2] + 4*pairs[3,3] + 3*pairs[4,4],
                 3*pairs[2,4], 2*pairs[3,4], 2*pairs[2,3])
        return coeff, pairs

    @lru_cache(None)
    def sign(diff):
        if not any(diff):
            return 0
        q = 10**12
        while True:
            lo = hi = q * diff[0]
            for c, p in zip(diff[1:], (2, 3, 6)):
                f = isqrt(p * q * q)
                lo += c * f + min(0, c)
                hi += c * f + max(0, c)
            if lo > 0 or hi < 0:
                return 1 if lo > 0 else -1
            q *= q  # Basis independence guarantees termination.

    best = {}
    counts = []
    level = {()}
    while level:
        seen, nxt = set(), set()
        for parent in level:
            for e in range(2 * n):
                if e in parent:
                    continue
                C = canonical(parent + (e,))
                if C in seen:
                    continue
                seen.add(C)
                if not passes(C):
                    continue
                nxt.add(C)
                coeff, _ = stats(C)
                common = set(ends(C[0]))
                for h in C[1:]:
                    common.intersection_update(ends(h))
                groups = ("all",) if common else ("all", "no_common_hub")
                for group in groups:
                    old = best.get(group)
                    cmp = -1 if old is None else sign(tuple(a-b for a,b in zip(coeff, old[0])))
                    if cmp < 0 or (cmp == 0 and C < old[1]):
                        best[group] = coeff, C
        if nxt:
            labeled = sum(len({rotate(C, s) for s in range(n)}) for C in nxt)
            counts.append((len(next(iter(nxt))), len(nxt), labeled))
        # Deleting a chord cannot lower the radius, so no passing orbit is missed.
        level = nxt

    print("k", k, "(number of chords, rotation orbits, labeled sets)", counts, flush=True)
    for group, (coeff, C) in best.items():
        chords = [ends(e) for e in C]
        adj = [[] for _ in range(n)]
        for v, w in cycle + chords:
            adj[v].append(w)
            adj[w].append(v)
        ecc = []
        for v in range(n):
            dist = {v: 0}
            queue = deque([v])
            while queue:
                x = queue.popleft()
                for y in adj[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        queue.append(y)
            assert len(dist) == n
            ecc.append(max(dist.values()))
        assert min(ecc) == k - 1
        print(group, "min_12R_coeff", coeff, "chords", chords,
              "ecc_hist", sorted(Counter(ecc).items()),
              "degree_pairs", sorted(stats(C)[1].items()), flush=True)

for k in (12, 24, 48):
    exhaust(k)
```
