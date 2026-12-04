```python
from collections import Counter
from functools import cache
from math import comb, gcd

N = 21
F = (1 << N) - 1
H = range(0, N, 3)

def rot(x, t):
    return ((x << t) & F) | (x >> (N - t))

def points(x):
    return [i for i in range(N) if x >> i & 1]

@cache
def orbit(p):
    return tuple(rot(p, h) for h in H)

@cache
def eligible_classes(p):
    if any(not (p & rot(p, h)) for h in (3, 6, 9)):
        return ()
    return tuple(min(orbit(rot(p, t))) for t in range(3))

def weights(d):
    xs = points(d)
    neg = sum(1 << (-x % N) for x in xs)
    masks = [F]
    for x in xs:
        wx = rot(neg, x)  # t belongs iff x is in D+t
        masks += [p & wx for p in masks]
    incidences = Counter()
    for p, count in Counter(masks).items():
        for r in eligible_classes(p):
            incidences[r] += 7 * count
    # Every distinct hole was counted once per witnessing shift.
    assert all(v % p.bit_count() == 0 for p, v in incidences.items())
    return {p: v // p.bit_count() for p, v in incidences.items()}

def direct_weights(d):
    witness = {}
    for t in range(N):
        a = rot(d, t)
        x = a
        while True:
            witness[x] = witness.get(x, 0) | (1 << t)
            if not x:
                break
            x = (x - 1) & a
    counts = Counter(witness.values())
    w = Counter()
    for p, v in counts.items():
        phases = orbit(p)
        if all(p & r for r in phases):
            w[min(phases)] += v
    return len(witness), len(counts), w

def anchor_bound(w):
    # Every clique has a first class in this ordering.
    ordered = sorted(w, key=lambda p: (p.bit_count(), -w[p], p))
    best = 0
    for i, p in enumerate(ordered):
        pool = w[p]
        phases = orbit(p)
        for q in ordered[i + 1:]:
            if all(q & r for r in phases):
                pool += w[q]
        best = max(best, pool)
    return best

Q = set(range(7)) - {0, 1, 3}
B = {3*x for x in Q} | {(1-3*x) % N for x in Q}
D = F ^ sum(1 << x for x in B)
w = weights(D)
nholes, nmasks, direct = direct_weights(D)
assert direct == w
print("opposite B,D:", sorted(B), points(D))
print("opposite: distinct holes, distinct masks, eligible H-classes, eligible holes, first-class upper bound:",
      nholes, nmasks, len(w), sum(w.values()), anchor_bound(w), flush=True)

units = [a for a in range(N) if gcd(a, N) == 1]
seen = set()
stages = Counter()
layer_stats = {}
top = []
unresolved = []
largest_raw = (0, 0)
for d in range(1 << N):
    if d.bit_count() != 10 or d in seen:
        continue
    xs = points(d)
    for a in units:
        ad = sum(1 << (a*x % N) for x in xs)
        seen.update(rot(ad, t) for t in range(N))
    w = weights(d)
    raw = sum(w.values())
    largest_raw = max(largest_raw, (raw, d))
    bound = raw
    if raw < 1025:
        stage = "eligible pool"
    else:
        bound = anchor_bound(w)
        stage = "first-class bound" if bound < 1025 else "needs clique search"
    stages[stage] += 1
    layers = tuple(sorted(sum(x % 3 == r for x in xs) for r in range(3)))
    stats = layer_stats.setdefault(layers, [0, 0, 0])
    stats[0] += 1
    stats[1] = max(stats[1], raw)
    stats[2] += bound >= 1025
    top.append((bound, raw, len(w), d))
    if bound >= 1025:
        unresolved.append(d)
assert len(seen) == comb(21, 10)
print("ten-point labelled sets / affine classes:", len(seen), len(top))
print("screening:", dict(stages))
print("layer profile: [classes, max eligible holes, unresolved]:", sorted(layer_stats.items()))
print("largest raw pool:", largest_raw[0], points(largest_raw[1]))
print("largest (upper bound, raw, classes, D):",
      [(b, r, k, points(d)) for b, r, k, d in sorted(top, reverse=True)[:8]])
print("unresolved count / first 25 masks:", len(unresolved), unresolved[:25])
```
