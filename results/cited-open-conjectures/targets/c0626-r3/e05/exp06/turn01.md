```python
from itertools import combinations, product
from collections import Counter

P = (0, 1, 2, 4, 7)
A = tuple(range(8)) + P  # singleton fibres first, tripled fibres last

def sx(values):
    r = 0
    for v in values:
        r ^= v
    return r

for j in (2, 3):
    assert {sx(t) for t in combinations(P, j)} == set(range(1, 8))

rows = []
for k in (6, 8):
    for I in combinations(range(13), k):
        if sx(A[i] for i in I):
            continue
        m = sum(1 << i for i in I)
        c = sum(b for b in (1, 2, 4)
                if (sum(bool(A[i] & b) for i in I) // 2) % 2)
        rows.append((m, (m << 3) | c))
print("long-zero rows by size:", Counter(m.bit_count() for m, _ in rows))

# Adding any affine F2^3 -> F2^2 function to the short labels preserves
# every even, long-zero mask. Normalize singleton labels at 0,1,2,4 to 0.
free = (3, 5, 6, 7)
def masks(labels):
    return tuple(sum(1 << i for i, v in enumerate(labels) if v & b)
                 for b in (1, 2))

survivors = []
stats = Counter()
for values in product(range(4), repeat=4):
    singles = [0] * 8
    for a, v in zip(free, values):
        singles[a] = v
    for diffs in product((1, 2, 3), repeat=5):
        labels = singles + [singles[a] ^ d for a, d in zip(P, diffs)]
        b0, b1 = masks(labels)
        pivots = [0] * 16
        rank = 0
        for m, row in rows:
            if ((m & b0).bit_count() | (m & b1).bit_count()) & 1:
                continue
            # Avoidance forces XOR_{i in m} u_i = c in all three bits.
            while row >= 8:
                h = row.bit_length() - 1
                if not pivots[h]:
                    pivots[h] = row
                    rank += 1
                    break
                row ^= pivots[h]
            else:
                if row:
                    stats["inconsistent", rank] += 1
                    break
        else:
            survivors.append((tuple(labels), rank))
            stats["consistent", rank] += 1

assert sum(stats.values()) == 4**4 * 3**5
print("normalized projections:", sum(stats.values()),
      "labelled projections:", 4**4 * sum(stats.values()))
print("outcomes by elimination rank:", sorted(stats.items()))
print("survivors:", len(survivors), "first five:", survivors[:5])
```
