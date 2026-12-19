```python
from collections import Counter, deque
from functools import lru_cache
from math import exp, isqrt
from random import Random

Q = 10**24
ZERO = (0, (), 0, 0)  # radius, degree-product counts, lower bound on 2RQ, edge count

@lru_cache(None)
def weight(p):
    return isqrt((4 * Q * Q) // p)

def better(a, t, b, u):
    """Exact comparison: is 2t-2R(a) > 2u-2R(b)?"""
    delta = 2 * (t - u) * Q - a[2] + b[2]
    if delta > a[3]:
        return True
    if delta < -b[3]:
        return False
    if a[1] == b[1]:
        return t > u
    from sympy import sqrt
    diff = Counter(dict(b[1]))
    diff.subtract(dict(a[1]))
    exact = 2 * (t - u) + sum(2 * c * sqrt(p) / p for p, c in diff.items() if c)
    return bool(exact > 0)

def certificate(k, j, chords):
    n = 2 * k
    adj = [set() for _ in range(n)]
    for a, b in [(v, (v + 1) % n) for v in range(n)] + sorted(chords):
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    ecc = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        queue = deque([s])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if d[w] == -1:
                    d[w] = d[v] + 1
                    queue.append(w)
        assert min(d) == 0
        ecc.append(max(d))
    pairs = Counter(tuple(sorted((len(adj[v]), len(adj[w]))))
                    for v in range(n) for w in adj[v] if v < w)
    return dict(k=k, j=j, chords=sorted(chords), eccentricities=ecc,
                radius=min(ecc), degree_pair_counts=sorted(pairs.items()))

def search(k, j):
    n, floor = 2 * k, k - j
    rng = Random(260203 + 1000 * k + j)
    empty = frozenset()
    cycle = tuple((v, (v + 1) % n) for v in range(n))
    allowed = tuple((a, b) for a in range(n) for b in range(a + 1, n)
                    if 2 <= min(b - a, n - b + a) <= 2 * j + 1)
    incident = [tuple(e for e in allowed if v in e) for v in range(n)]
    starts = [1 << v for v in range(n)]
    full = (1 << n) - 1

    @lru_cache(maxsize=5100)
    def evaluate(chords):
        # Bit s in balls[v] means dist(s,v) <= r after BFS round r.
        balls = starts
        for r in range(1, k + 1):
            old = balls
            balls = [a | b | c for a, b, c in
                     zip(old[-1:] + old[:-1], old, old[1:] + old[:1])]
            for v, w in chords:
                balls[v] |= old[w]
                balls[w] |= old[v]
            if full in balls:
                break
        assert full in balls
        if r < floor:
            return None
        degrees = [2] * n
        for v, w in chords:
            degrees[v] += 1
            degrees[w] += 1
        counts = Counter(degrees[v] * degrees[w] for v, w in cycle)
        counts.update(degrees[v] * degrees[w] for v, w in chords)
        return (r, tuple(sorted(counts.items())),
                sum(c * weight(p) for p, c in counts.items()), n + len(chords))

    best_ch, best = empty, evaluate(empty)
    actual_ch = actual = None
    feasible = 0
    for epoch in range(5):
        cur = best_ch if epoch in (2, 4) else empty
        state = evaluate(cur)
        span = min(k, 2 * j + 1)
        base = rng.randrange(n)
        hubs = (base, (base + rng.randint(1, span)) % n,
                (base + rng.choice((k, -span, span)) + rng.randrange(3)) % n)
        for step in range(1000):
            edges = tuple(sorted(cur))
            roll = rng.random()
            remove = bool(edges) and roll < 0.49
            add = not remove or roll >= 0.20
            dropped = rng.choice(edges) if remove else None
            cand = cur - {dropped} if remove else cur
            if add:
                for _ in range(24):
                    z = rng.random()
                    if dropped is not None and z < 0.30:
                        e = rng.choice(incident[rng.choice(dropped)])
                    elif edges and z < 0.62:
                        e = rng.choice(incident[rng.choice(rng.choice(edges))])
                    elif z < 0.91:
                        e = rng.choice(incident[rng.choice(hubs)])
                    else:
                        e = rng.choice(allowed)
                    if e not in cur:
                        break
                else:
                    e = rng.choice([e for e in allowed if e not in cur])
                cand = cand | {e}
            rec = evaluate(cand)
            if rec is None:
                continue
            feasible += 1
            if better(rec, floor, best, floor):
                best_ch, best = cand, rec
            if cand and (actual is None or better(rec, rec[0], actual, actual[0])):
                actual_ch, actual = cand, rec
            # Only the walk uses a rounded score; record and hit comparisons are exact.
            gain = (state[2] - rec[2]) / Q
            temp = 0.003 + 0.08 * (1 - step / 1000)**2
            if gain >= 0 or rng.random() < exp(gain / temp):
                cur, state = cand, rec

    def summary(rec, t):
        return round(2 * t - rec[2] / Q, 8)
    print("k,j", (k, j), "proposals", 5000, "floor_passes", feasible,
          "distinct_scored_or_rejected", evaluate.cache_info().misses,
          "best_S-2j", summary(best, floor), "radius", best[0],
          "best_product_counts", best[1],
          "best_noncycle_2rad-2R", summary(actual, actual[0]), flush=True)
    hit = better(actual, actual[0], ZERO, 0)
    if hit:
        cert = certificate(k, j, actual_ch)
        assert cert["radius"] == actual[0]
        print("EXACT HIT", cert, flush=True)
    evaluate.cache_clear()
    return (best, floor, k, j, best_ch), (actual, actual[0], k, j, actual_ch), hit

winners = [None, None]
hits = 0
for k in (12, 24, 48):
    for j in range(1, 7):
        target, actual, hit = search(k, j)
        hits += hit
        for i, row in enumerate((target, actual)):
            prev = winners[i]
            if prev is None or better(row[0], row[1], prev[0], prev[1]):
                winners[i] = row
print("parameter_pairs_with_hit", hits)
for label, (rec, t, k, j, chords) in zip(("BEST TARGET", "BEST ACTUAL NONCYCLE"), winners):
    cert = certificate(k, j, chords)
    assert cert["radius"] == rec[0]
    print(label, cert)
```
