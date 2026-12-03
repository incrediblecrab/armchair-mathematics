```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

def mask(xs):
    return sum(1 << x for x in set(xs))

def rotations(m, n):
    full = (1 << n) - 1
    return tuple(((m << t) & full) | (m >> (n - t)) for t in range(n))

@cache
def affine_type(m, n):
    xs = [i for i in range(n) if (m >> i) & 1]
    return min(min(rotations(mask((u*x) % n for x in xs), n))
               for u in range(1, n) if gcd(u, n) == 1)

def peel(d, n):
    placements = {}
    for t, block in enumerate(rotations(d, n)):
        h = block
        while True:
            placements[h] = placements.get(h, 0) | (1 << t)
            if h == 0:
                break
            h = (h - 1) & block

    weights = Counter(placements.values())
    assert sum(w * z.bit_count() for z, w in weights.items()) == 512*n
    assert sum(w for z, w in weights.items() if z & 1) == 512

    # A simultaneous peeling round preserves translation symmetry.
    unseen = {z for z in weights if z.bit_count() >= 2}
    orbits = []
    while unseen:
        r = next(iter(unseen))
        orbit = set(rotations(r, n))
        assert orbit <= unseen and all(weights[z] == weights[r] for z in orbit)
        unseen -= orbit
        orbits.append((r, orbit, weights[r]))

    history = []
    while True:
        active = [(z, w) for _, orbit, w in orbits for z in orbit]
        history.append((len(active), sum(w for z, w in active)))
        if not active:
            break
        keep = [(r, orbit, w) for r, orbit, w in orbits
                if sum(v for z, v in active if z & r) >= 513]
        if len(keep) == len(orbits):
            break
        orbits = keep
    return history

# The largest discrepancy had 162 tied affine pairs. Check whether the
# top-six result persists throughout the same proposed parameter family.
for n in (32, 35):
    pairs = set()
    example = {}
    raw = 0
    for a in range(3, 10):
        for b, c in combinations(range(1, n), 2):
            ds = [mask((x + sign*y) % n for x in (0, 1, a) for y in (0, b, c))
                  for sign in (1, -1)]
            if ds[0].bit_count() != 9:
                continue
            assert ds[1].bit_count() == 9
            p, q = (affine_type(d, n) for d in ds)
            if p == q:
                continue
            raw += 1
            pairs.add(tuple(sorted((p, q))))
            for k, sign in ((p, "+"), (q, "-")):
                example.setdefault(k, (a, b, c, sign))

    histories = {k: peel(k, n) for k in sorted(example)}
    hard = {k for k, h in histories.items() if h[-1][0]}
    print("n, eligible parameters, affine pairs, individual affine shapes:",
          n, raw, len(pairs), len(histories))
    print("pairs excluded on both sides:", sum(not ({p, q} & hard) for p, q in pairs))
    print("empty-core shapes by number of simultaneous rounds:",
          sorted(Counter(len(h)-1 for k, h in histories.items() if k not in hard).items()))
    print("maximum remaining hole weight after each round, starting at round 0:",
          [max(h[min(i, len(h)-1)][1] for h in histories.values())
           for i in range(max(map(len, histories.values())))])
    print("nonempty cores:", len(hard))
    for k in sorted(hard):
        print("CORE", n, hex(k), example[k], histories[k])
```
