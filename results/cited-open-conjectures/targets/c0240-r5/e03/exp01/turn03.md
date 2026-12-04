```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd

n = 28
full = (1 << n) - 1
units = tuple(u for u in range(n) if gcd(u, n) == 1)
rows = [tuple(range(r, n, 4)) for r in range(4)]

def rot(b, t):
    return ((b << t) | (b >> (n - t))) & full

@lru_cache(None)
def canon(b, c=0):
    # For c != 0, an affine map must also preserve the marked satellite
    # coset c + 4Z. Translating B itself leaves shift differences unchanged.
    return min(rot(sum(1 << ((u*x) % n) for x in range(n) if b >> x & 1), t)
               for u in units if (u*c - c) % 4 == 0 for t in range(n))

def exact_counts(b, c):
    shifts = (0,) + tuple(range(c, n, 4))
    copies = [rot(b, t) for t in shifts]
    union = [0] * 256
    for q in range(1, 256):
        bit = q & -q
        union[q] = union[q ^ bit] | copies[bit.bit_length() - 1]
    # Superset Mobius inversion: w[q] counts sets S containing exactly
    # the translates indexed by q, among the eight marked translates.
    w = [1 << (n - v.bit_count()) for v in union]
    for j in range(8):
        for q in range(256):
            if not (q >> j & 1):
                w[q] -= w[q | (1 << j)]
    star = 1 << (n - b.bit_count())
    assert min(w) >= 0 and sum(w) == 1 << n and sum(w[1::2]) == star
    add = sum(w[q] for q in range(0, 256, 2) if (q >> 1).bit_count() >= 3)
    delete = sum(w[q] for q in range(1, 256, 2) if (q >> 1).bit_count() < 5)
    a3 = sum(w[q] for q in range(256) if (q >> 1).bit_count() >= 3)
    assert star + add - delete <= a3
    return star, a3, add, delete

# Turn 2 exhaustively reduced A3 > star to these 896 labelled masks.
# Regenerate them, including empty H; do not identify them with the
# historical shortlist just because their count might agree.
masks = set()
proved = set()
for r in range(4):
    others = [j for j in range(4) if j != r]
    for h in range(8):
        core = sum(1 << x for i, j in enumerate(others) if h >> i & 1
                   for x in rows[j])
        for p in (1, 2):
            for P in combinations(rows[r], p):
                b = core | sum(1 << x for x in P)
                masks.add(b)
for p in (1, 2):
    for h in range(1, 8):
        b = sum(1 << x for x in range(n)
                if (x % 4 and h >> (x % 4 - 1) & 1)
                or (x % 4 == 0 and x % 7 < p))
        proved.add(canon(b))
assert len(masks) == 896 and len(proved) == 10

for c in (1, 2, 3):
    mult = Counter(canon(b, c) for b in masks)
    signs = Counter()
    wins = defaultdict(list)
    for b, m in sorted(mult.items()):
        star, a3, add, delete = exact_counts(b, c)
        assert a3 > star
        gain = add - delete
        signs[(gain > 0) - (gain < 0)] += m
        if gain > 0:
            wins[canon(b)].append((f"{b:07x}", m, add, delete, gain))
    print("satellite coset", c, "mod 4;",
          "labelled signs", sorted(signs.items()),
          "positive marked orbits", sum(map(len, wins.values())),
          "positive unmarked orbits", len(wins),
          "unmatched canonical B", [f"{b:07x}" for b in sorted(wins.keys()-proved)])
    if c == 1:
        print("unmarked B : (marked B, orbit size, added, deleted, relaxed gain)")
        for b, records in sorted(wins.items()):
            print(f"{b:07x}", records)
```
