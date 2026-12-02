```python
from collections import Counter

M = 256
FULL = (1 << M) - 1
powers = [pow(3, i, 512) for i in range(128)]
assert powers[64] == 257 and len(set(powers + [(-x) % 512 for x in powers])) == 256

def hole_prefixes(sign, a):
    masks = [0]
    for i in range(64):
        t = sign * powers[(a + i + 64 * (i % 2)) % 128] % 512
        bit = 1 << (t // 2)  # odd residue t = 2j+1 corresponds to bit j
        assert not (masks[-1] & bit)
        masks.append(masks[-1] | bit)
    return masks

plus = hole_prefixes(1, 0)
minus = [hole_prefixes(-1, a) for a in range(128)]
total = passed = 0

print("o masks required max_active maximizers survivors example=(L+,L-,a-) example_steps")
for o in range(161, 171):
    holes = M - o
    required = (321 - o - 126 + 1) // 2
    hist = Counter()
    best = -1
    survivors = []
    for lp in range(holes - 64, 65):
        lm = holes - lp
        for a in range(128):
            J = FULL ^ (plus[lp] | minus[a][lm])
            assert J.bit_count() == o
            periodic = J | (J << M)
            steps = tuple(k for k in range(1, 129)
                          if not (J & (periodic >> k) & (periodic >> (2*k))))
            n = len(steps)
            hist[n] += 1
            if n > best:
                best = n
                example = (lp, lm, a)
                best_J, best_steps = J, steps
            if n >= required:
                survivors.append((lp, lm, a))

    # Independently check the maximizing example directly in the residue group.
    O = {2*j + 1 for j in range(M) if (best_J >> j) & 1}
    direct = tuple(k for k in range(1, 129)
                   if not any((t + 2*k) % 512 in O and (t + 4*k) % 512 in O
                              for t in O))
    assert direct == best_steps
    count = sum(hist.values())
    assert count == 128 * (129 - holes)
    total += count
    passed += len(survivors)
    print(o, count, required, best, hist[best], len(survivors), example, best_steps)
    if survivors:
        print("first surviving parameters:", survivors[:10])

assert total == 49280
print("total parameter choices:", total, "total surviving:", passed)
```
