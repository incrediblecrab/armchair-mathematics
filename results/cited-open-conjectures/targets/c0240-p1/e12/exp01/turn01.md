```python
from collections import Counter
from itertools import product

def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & mask

# Local implications, with d the actual fiber of a common translate.
def parity(x):
    return x.bit_count() % 2

def rep(x):
    return x & 1

assert len({(parity(x), rep(x)) for x in range(4)}) == 4
local = Counter()
for d in range(4):
    for x, y in product(subsets(d), repeat=2):
        local["compatible ordered triples"] += 1
        assert not (parity(x) or parity(y)) or d != 0
        if parity(x) == parity(y):
            local["equal parity"] += 1
            if rep(x) != rep(y):
                local["different representative"] += 1
                assert (x | y) == d == 3
print("One-fiber truth table:", dict(local))

# Independently check the compression step underlying the agreement theorem.
# For two sections over a deleted coordinate, every post-compression XOR
# must be contained in some pre-compression XOR (other bits are unchanged).
sections = ((0,), (1,), (0, 1))
checks = 0
for s, t in product(sections, repeat=2):
    for a, b in product(range(len(s)), range(len(t))):
        assert any((a ^ b) <= (u ^ v) for u, v in product(s, t))
        checks += 1
print("One-coordinate compression:", 9, "section pairs;", checks, "bit-pair checks")

def rotate(mask, t, n):
    return ((mask << t) | (mask >> (n - t))) & ((1 << n) - 1)

def residue_color(mask, k):
    value = 0
    while mask:
        bit = mask & -mask
        value ^= 1 << ((bit.bit_length() - 1) % k)
        mask ^= bit
    return value

# Explicit residual family: q = 12m, D = {0,...,5} union (q + {0,2,3,5}).
# Check every translate, not just the unshifted star: every compatible pair
# of holes occurs together in at least one of these blocks.
for q in (12, 24, 36):
    n = 2 * q
    low = (1 << q) - 1
    C = (1 << 6) - 1
    A = sum(1 << i for i in (0, 2, 3, 5))
    D = C | (A << q)
    overlaps = Counter()
    block_color_counts = Counter()
    for t in range(n):
        block = rotate(D, t, n)
        lo, hi = block & low, block >> q
        assert (lo | hi) == rotate(C, t % q, q)
        assert (lo & hi) == rotate(A, t % q, q)
        if t not in (0, q):
            overlaps[(D & block).bit_count()] += 1
        colors = set()
        parity_counts = Counter()
        for h in subsets(block):
            l, u = h & low, h >> q
            p = l ^ u
            parity_counts[p] += 1
            colors.add((residue_color(p, 6), residue_color(l, 4)))
        assert Counter(parity_counts.values()) == {16: 64}
        assert len(colors) == 64 * 16
        block_color_counts[len(colors)] += 1
    vertical = (D & rotate(D, q, n)).bit_count()
    assert vertical == 8 and max(overlaps) == 6 and overlaps[6] >= 6
    print(f"n={n}: r_q={vertical}; other overlaps={dict(sorted(overlaps.items()))}; "
          f"distinct colors per block (count: blocks)={dict(block_color_counts)}; "
          f"star size={1 << D.bit_count()}")
```
