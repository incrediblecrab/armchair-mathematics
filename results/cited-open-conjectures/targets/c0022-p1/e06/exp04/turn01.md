```python
from collections import Counter
from functools import reduce
from operator import xor

def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & (1 << 11):
            a ^= (1 << 11) | 5
    return r

def fpow(a, n):
    r = 1
    while n:
        if n & 1:
            r = mul(r, a)
        a = mul(a, a)
        n >>= 1
    return r

h = [fpow(2, 89*j) for j in range(23)]
assert len(set(h)) == 23 and fpow(2, 89*23) == 1
red = [1 | (v << 1) for v in h]

# Track the column subsets during binary elimination to recover the full kernel.
pivots, kernel = {}, []
for j, v in enumerate(red):
    w = 1 << j
    while v:
        p = v.bit_length() - 1
        if p not in pivots:
            pivots[p] = (v, w)
            break
        a, b = pivots[p]
        v, w = v ^ a, w ^ b
    else:
        kernel.append(w)
words = [0]
for w in kernel:
    words += [u ^ w for u in words]
octads = sorted(tuple(j for j in range(23) if w >> j & 1)
                for w in words if w.bit_count() == 8)
print("binary rank:", len(pivots), "kernel weights:",
      sorted(Counter(w.bit_count() for w in words).items()))

# A group element has two 12-bit planes: low digits, then high digits.
M = (1 << 12) - 1
def add(a, b):
    return (a ^ b) ^ (((a & b) & M) << 12)

def neg(a):
    return a ^ ((a & M) << 12)

def coords(a):
    return tuple(((a >> i) & 1) + 2*((a >> (12+i)) & 1) for i in range(12))

for name, gamma in [("0", 0), ("1", 1), ("alpha", 2)]:
    s = [r | ((mul(gamma, fpow(v, 5)) << 1) << 12) for r, v in zip(red, h)]
    hits, witness = Counter(), None
    for J in octads:
        total = reduce(add, (s[j] for j in J), 0)
        assert total & M == 0
        # Flipping sign j adds 2*s_j, i.e. red[j] in the high plane.
        flips = [0]
        for j in J:
            flips += [u ^ red[j] for u in flips]
        masks = [m for m, u in enumerate(flips) if u == total >> 12]
        hits[len(masks)] += 1
        if masks and witness is None:
            signs = tuple(-1 if masks[0] >> t & 1 else 1 for t in range(8))
            witness = J, signs
    print(name, "signings per octad -> number of octads:", sorted(hits.items()),
          "total vanishing signings:", sum(k*v for k, v in hits.items()))
    if witness is None:
        print(name, "survives signed-octad screen")
        continue

    J, signs = witness
    signed = [s[j] if e == 1 else neg(s[j]) for j, e in zip(J, signs)]
    x = reduce(add, signed[:4], 0)
    assert x == neg(reduce(add, signed[4:], 0))
    assert all(sum(e*coords(s[j])[i] for j, e in zip(J, signs)) % 4 == 0
               for i in range(12))
    y = reduce(add, (s[0], s[0], s[1], s[1]), 0)

    # Only the radius-three ball is needed to certify both shell-four counts.
    steps = {(j, e): s[j] if e == 1 else neg(s[j])
             for j in range(23) for e in (1, -1)}
    assert len(set(steps.values())) == 46
    shell = seen = {0}
    sizes = [1]
    for _ in range(3):
        shell = {add(v, t) for v in shell for t in steps.values()} - seen
        seen = seen | shell
        sizes.append(len(shell))
    assert x not in seen and y not in seen
    def incoming(v):
        return [label for label, t in steps.items() if add(v, neg(t)) in shell]
    bx, by = incoming(x), incoming(y)
    assert len(bx) >= 8 and len(by) == 4
    print(name, "octad indices:", J, "signs:", signs, "shells 0..3:", sizes)
    print("  octad midpoint:", coords(x), "backward count:", len(bx), "steps:", bx)
    print("  2*s[0]+2*s[1]:", coords(y), "backward count:", len(by), "steps:", by)
```
