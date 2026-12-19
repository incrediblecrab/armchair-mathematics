```python
from collections import Counter

def pos(i, h):
    return 5 * (i % 3) + h % 5

# Powers of x modulo x^4 + x + 1, encoded in the polynomial basis.
power = []
x = 1
for _ in range(15):
    power.append(x)
    x <<= 1
    if x & 16:
        x ^= 0b10011
assert x == 1 and len(set(power)) == 15

for c in range(5):
    placements = [(pos(i, h), pos(i, h+1), pos(i+1, h+c), pos(i+1, h+c+2))
                  for i in range(3) for h in range(5)]
    blocks = [sum(1 << p for p in t) for t in placements]
    Q = [sum(1 << j for j, b in enumerate(blocks) if s & b == b)
         for s in range(1 << 15)]
    weights = Counter(Q)
    star = sum(w for q, w in weights.items() if q & 1)

    for k in (10, 5):
        cols = [power[(k*i + 3*h) % 15] for i in range(3) for h in range(5)]
        words = [sum((((a & v).bit_count() % 2) << j) for j, v in enumerate(cols))
                 for a in range(16)]
        if all(len({w & b for w in words}) == 16 for b in blocks):
            break
    else:
        raise AssertionError(f"No basis certificate for c={c}")

    # Each coset has exactly one representative zero on the untranslated B.
    # Within each coset, check the intersection condition directly using Q.
    cosets = 0
    for r in range(1 << 15):
        if r & blocks[0]:
            continue
        seen = 0
        for w in words:
            q = Q[r ^ w]
            assert not (q & seen), (c, r, w)
            seen |= q
        assert seen == (1 << 15) - 1
        cosets += 1
    assert star == cosets == 2048
    print(f"c={c} k={k} base_columns={[cols[p] for p in placements[0]]} "
          f"distinct_nonempty_Q={len(weights)-1} empty_Q_weight={weights[0]} "
          f"star={star} coset_upper_bound={cosets}")
```
