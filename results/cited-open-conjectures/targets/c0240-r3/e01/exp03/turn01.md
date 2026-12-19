```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

FULL = 127
A = FULL ^ sum(1 << i for i in (0, 1, 3))
pop = [i.bit_count() for i in range(128)]

def rot(e, t):
    return ((e << t) | (e >> (7 - t))) & FULL

def points(e):
    return tuple(i for i in range(7) if e & (1 << i))

# Bit t of shifts[e][x] says e+t is contained in x.
shifts = []
for e in range(128):
    orbit = [rot(e, t) for t in range(7)]
    shifts.append([sum(1 << t for t, b in enumerate(orbit) if x & b == b)
                   for x in range(128)])

tail = [sum(comb(7, j) for j in range(b, 8)) for b in range(9)]
regions = []
for asc in combinations_with_replacement(range(9), 8):
    h = asc[::-1]  # Row i contains columns h[i],...,7; 8 means empty.
    mins = tuple((i, b) for i, b in enumerate(h) if b < (h[i-1] if i else 8))
    mass = sum(comb(7, i) * tail[b] for i, b in enumerate(h))
    need = 0
    for j, (a, b) in enumerate(mins):
        for u, v in mins[:j+1]:
            r, s = max(0, a+u-7), max(0, b+v-7)
            need |= 1 << (8*r+s)
    regions.append((mass, need, mins))
assert len(regions) == 12870
control = next(r for r in regions if r[2] == ((6, 0),))

records = []
for c in range(127):  # Empty control and all 126 nonempty proper C.
    ta, tc = shifts[A], shifts[c]
    bad = 0
    for x in range(128):
        for y in range(128):
            if not ((ta[x] & tc[y]) or (tc[x] & ta[y])):
                bad |= 1 << (8*pop[x] + pop[y])

    valid = [r for r in regions if not (r[1] & bad)]
    mass, need, mins = max(valid, key=lambda r: r[0])
    target = 1 << (14 - pop[A] - pop[c])
    wins = sum(r[0] > target for r in valid)
    ties = sum(r[0] == target for r in valid)
    records.append((c, mass, mins, target, len(valid), ties, wins))
    if c == 0:
        assert control[0] == target == 1024 and not (control[1] & bad)

for k in range(7):
    rows = [r for r in records if pop[r[0]] == k]
    best = max(rows, key=lambda r: r[1])
    print(f"|C|={k} target={best[3]}",
          "max_size:number_of_C=", dict(sorted(Counter(r[1] for r in rows).items())),
          "region_totals(valid,equal,strict)=", tuple(sum(r[j] for r in rows) for j in (4,5,6)),
          "best_witness(C,minima)=", (points(best[0]), best[2]))

# Independently verify the closest nonempty example (or a strict winner)
# on actual family members, without using the minimum-profile criterion.
c, mass, mins, target, *_ = max(records[1:], key=lambda r: Fraction(r[1], r[3]))
blocks = set()
for t in range(7):
    a, b = rot(A, t), rot(c, t)
    blocks.update((a | (b << 7), b | (a << 7)))
covers = [any((x & b) == b for b in blocks) for x in range(1 << 14)]
family = [x for x in range(1 << 14)
          if any(pop[x & FULL] >= a and pop[x >> 7] >= b for a, b in mins)]
failures = sum(not covers[x & y] for i, x in enumerate(family) for y in family[i:])
assert len(family) == mass and failures == 0
print("best_nonempty_ratio=", Fraction(mass, target), "C=", points(c), "minima=", mins,
      "size=", mass, "target=", target, "unordered_pairs_including_self=", mass*(mass+1)//2,
      "failed_pairs=", failures)
```
