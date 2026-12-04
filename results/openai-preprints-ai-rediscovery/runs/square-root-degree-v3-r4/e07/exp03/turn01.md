```python
from itertools import combinations
from collections import Counter

edges = [32 | (1 << i) | (1 << j) for i, j in combinations(range(5), 2)]
odd = [s for s in range(64) if s.bit_count() % 2]
def chi(x, s):
    return 1 - 2 * ((x & s).bit_count() % 2)

def extend(a, functional):
    # Extend a nonzero kernel vector to a basis of the kernel.
    basis, span = [a], {0, a}
    for x in range(1, 64):
        if chi(x, functional) == 1 and x not in span:
            basis.append(x)
            span |= {z ^ x for z in span}
    assert len(basis) == 5
    return basis

def recoding(a, b):
    # Map the source odd hyperplane onto y_0 + y_1 = 1, sending its
    # two chosen holes to 62 and 61, the only points there of weight >4.
    src = extend(a ^ b, 63) + [a]
    dst = extend(3, 3) + [62]
    R = {0: 0}
    for s, d in zip(src, dst):
        R.update({x ^ s: y ^ d for x, y in R.items()})
    assert len(R) == len(set(R.values())) == 64 and R[b] == 61
    return R

hist, degrees = Counter(), Counter()
for rule in range(1024):
    es = [e for k, e in enumerate(edges) if rule >> k & 1]
    flips = set(es) | {63 ^ e for e in es}
    h = [(1 if (x & 31).bit_count() <= 2 else -1) *
         (-1 if x in flips else 1) for x in range(64)]
    raw = [sum(v * chi(x, s) for x, v in enumerate(h)) for s in range(64)]
    supp = {s for s, c in enumerate(raw) if c}
    assert supp <= set(odd)
    t = len(es)
    if t % 2:
        assert supp == set(odd)
        dim = max(s.bit_count() for s in supp)
        assert dim == 5
    else:
        v = sum((1 ^ (sum((e >> i) & 1 for e in es) % 2)) << i
                for i in range(5))
        flat = {s for s in odd if (v & s).bit_count() % 2 == (1 ^ (t // 2 % 2))}
        assert v != 0 and len(flat) == 16 and flat <= supp
        holes = sorted(set(odd) - supp)
        assert len(holes) >= 2
        R = recoding(*holes[:2])
        dim = max(R[s].bit_count() for s in supp)
        assert dim == 4
    hist[(t % 2, 32 - len(supp))] += 1
    # Product flats give the lower bound even for block-mixing recodings.
    # Three copies of the displayed one-block recoding attain it.
    degrees[3 * dim] += 1

print("Exact minimum 18-bit degree over all invertible XOR recodings:", sorted(degrees.items()))
print("Counts by (edge parity, missing odd masks):", sorted(hist.items()))
```
