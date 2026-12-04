```python
from collections import Counter, defaultdict
from itertools import product
from math import gcd

N = 24
G = (1 << N) - 1
LIMIT = 2048

def rot(x, t):
    return ((x << t) & G) | (x >> (N - t))

def points(x):
    return tuple(i for i in range(N) if x >> i & 1)

def mask(xs):
    return sum(1 << x for x in xs)

def pattern(s):
    return G ^ mask((0, 8, 16, 1, 9, 17, 2, 10) +
                    tuple(j + 8*v for j, v in enumerate(s, 3)))

def affine_key(d):
    xs = points(d)
    return min(rot(y, t)
               for a in range(N) if gcd(a, N) == 1
               for y in [mask((a*x) % N for x in xs)]
               for t in range(N))

def witnesses(d):
    blocks = [rot(d, t) for t in range(N)]
    assert len(set(blocks)) == N and d.bit_count() == 11
    w = {}
    for t, b in enumerate(blocks):
        bit = 1 << t
        x = b
        while True:
            w[x] = w.get(x, 0) | bit
            if not x:
                break
            x = (x - 1) & b
    assert sum(p.bit_count() for p in w.values()) == N * LIMIT
    return w

def conflict_matching(pool, need):
    # Disjoint actual holes: each unit of mask weight can be spent only once.
    pool = sorted(pool, key=lambda e: (e[0].bit_count(), e[0]))
    ps = [p for p, k in pool]
    left = [k for p, k in pool]
    used = 0
    for i, p in enumerate(ps):
        if not left[i]:
            continue
        for j in range(i + 1, len(ps)):
            if left[j] and not (p & ps[j]):
                k = min(left[i], left[j])
                left[i] -= k
                left[j] -= k
                used += k
                if used >= need:
                    return used
                if not left[i]:
                    break
    return used

classes = defaultdict(list)
for s in product(range(3), repeat=5):
    classes[affine_key(pattern(s))].append(s)
print("labelled, affine classes, class-size histogram:",
      sum(map(len, classes.values())), len(classes),
      sorted(Counter(map(len, classes.values())).items()), flush=True)

by_m = {}
by_r = defaultdict(list)
hole_counts = []
oversized = []
unresolved = []
anchor_counts = Counter()
for members in classes.values():
    s = members[0]
    d = pattern(s)
    r = max((d & rot(d, t)).bit_count() for t in range(1, N))
    w = witnesses(d)
    hole_counts.append(len(w))
    freq = Counter(w.values())
    # Only the anchor is reduced by translation, never the family or its pool.
    seen = set()
    anchors = []
    for p in freq:
        if p.bit_count() >= 3 and p not in seen:
            orbit = {rot(p, t) for t in range(N)}
            assert all(freq[q] == freq[p] for q in orbit)
            anchors.append(min(orbit))
            seen.update(orbit)
    eligible = {m: [(q, k) for q, k in freq.items() if q.bit_count() >= m]
                for m in {p.bit_count() for p in anchors}}
    class_peak = 0
    for p in anchors:
        m = p.bit_count()
        anchor_counts[m] += 1
        pool = [(q, k) for q, k in eligible[m] if q & p]
        size = sum(k for q, k in pool)
        class_peak = max(class_peak, size)
        if m not in by_m or size > by_m[m][0]:
            x = next(x for x, q in w.items() if q == p)
            by_m[m] = (size, s, points(x), points(p))
        if size > LIMIT:
            matched = conflict_matching(pool, size - LIMIT)
            rec = (s, points(p), size, matched)
            oversized.append(rec)
            if size - matched > LIMIT:
                unresolved.append(rec)
    by_r[r].append(class_peak)

print("distinct witnessed holes per representative, min/max:", min(hole_counts), max(hole_counts))
print("max pool by m: m, anchor orbits tested, pool, s[3:8], anchor hole, witness shifts")
for m in sorted(by_m):
    print(m, anchor_counts[m], *by_m[m])
print("by maximum nonzero block overlap: overlap, classes, min/max class peak")
for r, peaks in sorted(by_r.items()):
    print(r, len(peaks), min(peaks), max(peaks))
print("oversized anchor orbits, affected classes:", len(oversized), len({v[0] for v in oversized}))
print("unresolved after matching:", len(unresolved))
if oversized:
    print("largest raw pool record (s, shifts, pool, disjoint conflicts):",
          max(oversized, key=lambda v: v[2]))
if unresolved:
    print("largest residuals:", sorted(unresolved, key=lambda v: v[2]-v[3], reverse=True)[:12])
else:
    print("All m>=3 anchors closed; m=1,2 have the one-block and two-block bounds.")
```
