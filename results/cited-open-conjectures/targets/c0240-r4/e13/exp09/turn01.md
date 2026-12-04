```python
from collections import Counter, defaultdict
from math import comb

rows = (7, 7, 3, 7, 6, 1, 0)
blocks = []
for a in range(7):
    for b in range(3):
        block = sum(1 << (3*((r+a) % 7) + (c+b) % 3)
                    for r, row in enumerate(rows) for c in range(3) if row >> c & 1)
        blocks.append(block)
assert len(set(blocks)) == 21 and all(x.bit_count() == 14 for x in blocks)

witness = {}
for i, block in enumerate(blocks):
    x = block
    while True:
        witness[x] = witness.get(x, 0) | (1 << i)
        if not x:
            break
        x = (x - 1) & block

row_starts = sum(1 << (3*r) for r in range(7))
weight = defaultdict(lambda: [0]*4)
for x, mask in witness.items():
    j = (x & (x >> 1) & (x >> 2) & row_starts).bit_count()
    weight[mask][j] += 1

def total(masks):
    p = [0]*4
    for m in masks:
        for i, v in enumerate(weight[m]):
            p[i] += v
    return tuple(p)

def at57(p):
    return sum(v*57**i for i, v in enumerate(p))

def shifted_gap(p):
    # Coefficients of principal(57+u) - p(57+u), in ascending order.
    return tuple(sum((principal[i]-p[i])*comb(i,j)*57**(i-j)
                     for i in range(j,4)) for j in range(4))

principal = (10976, 4704, 672, 32)
for i in range(21):
    assert total(m for m in weight if m >> i & 1) == principal
assert all(1 << i in weight for i in range(21))
print("profiles, masks, mask-size histogram:", len(witness), len(weight),
      sorted(Counter(m.bit_count() for m in weight).items()))
print("all profile polynomial:", total(weight))
print("21 maximal singleton-mask stars:", principal, "at k=2:", at57(principal))

multi = [m for m in weight if m.bit_count() >= 2]
triads = [7 << (3*a) for a in range(7)]
high = [m for m in multi if any(weight[m][2:])]
assert all(any(m & t == m for t in triads) for m in high)

# A maximal clique includes all profiles of every mask it uses.
# If it has no singleton and no high-degree mask, it is in this pool.
low = [m for m in multi if not any(weight[m][2:])]
p = total(low)
print("no-high pool: masks, polynomial, at k=2, shifted gap:",
      len(low), p, at57(p), shifted_gap(p))

# Otherwise choose any high-degree mask in the clique: every member must meet it.
types = Counter()
for h in high:
    pool = [m for m in multi if m & h]
    p = total(pool)
    types[(h.bit_count(), len(pool), p, at57(p), shifted_gap(p))] += 1
for key, count in sorted(types.items()):
    print("high-anchor bound (mask size, pool masks, P, P(57), shifted gap), multiplicity:",
          key, count)
```
