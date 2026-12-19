```python
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter

# Next no-packing lift case: exactly 18 equal-parity pairs and 10
# distinct leftover parities. In a four-free lift the 18 divided sums B
# are distinct. If 14 of them XOR to zero we are done. Otherwise test
# whether 12 of them can absorb the carry of four leftover terms.
def sx(xs):
    return reduce(xor, xs, 0)

def mask(xs):
    return reduce(int.__or__, (1 << x for x in xs), 0)

def classify(d, shortest):
    n = 1 << d
    full = (1 << n) - 1
    low = [mask(x for x in range(n) if not x & (1 << i)) for i in range(d)]

    def shift(a, v):
        # Translate a subset of F_2^d by v.
        while v:
            h = v & -v
            m = low[h.bit_length()-1]
            a = ((a & m) << h) | ((a >> h) & m)
            v -= h
        return a

    # t = XOR(B) is unchanged by translating 18 points. t=0 cannot
    # obstruct: 153 pairs in 63 directions force a four-XOR zero.
    # Otherwise t has an even representation of size <= d+1 using an
    # affine frame. Its shortest even representation is 2 or 6 (not 4).
    # Such a representation is affinely independent; normalize one point
    # to 0, its other points to units, then extend the frame inside B.
    seed = tuple([0] + [1 << i for i in range(d)])
    t = (1 << (shortest - 1)) - 1
    occ = mask(seed)
    pairs = mask(sx(p) for p in combinations(seed, 2))
    pool = full & ~occ & ~mask(t ^ sx(p) for p in combinations(seed, 3))
    if shortest == 6:
        pool &= ~shift(occ, t)
    hist = Counter()
    examples = {}
    nodes = 0

    def record(bits):
        B = tuple(i for i in range(n) if bits >> i & 1)
        assert len(B) == 18 and sx(B) == t
        # 12-sums are t plus the 6-sums, by indexed complementation.
        layers = [1] + [0]*6
        for i, b in enumerate(B):
            for j in range(min(i+1, 6), 0, -1):
                layers[j] |= shift(layers[j-1], b)
        assert not ((layers[4] >> t) & 1)
        holes = full & ~shift(layers[6], t)
        key = ((bits & shift(bits, t)).bit_count()//2, holes.bit_count())
        hist[key] += 1
        if key not in examples:
            examples[key] = (B, tuple(i for i in range(n) if holes >> i & 1))

    def search(bits, pairmask, available, total, need):
        nonlocal nodes
        nodes += 1
        if need == 1:
            last = 1 << (t ^ total)
            if available & last:
                record(bits | last)
            return
        while available.bit_count() >= need:
            bit = available & -available
            available -= bit
            x = bit.bit_length()-1
            rest = available & ~shift(pairmask, t ^ x)
            if shortest == 6:
                rest &= ~(1 << (t ^ x))
            if rest.bit_count() >= need-1:
                search(bits | bit, pairmask | shift(bits, x), rest,
                       total ^ x, need-1)

    search(occ, pairs, pool, sx(seed), 18-len(seed))
    print("affine rank", d, "shortest", shortest, "nodes", nodes,
          "normalized completions by (#t-pairs,#12-sum holes):",
          sorted(hist.items()), "examples", examples, flush=True)
    return sum(hist.values()), sum(v for (_, h), v in hist.items() if h)

bad = 0
for d in (5, 6):  # an affine 4-flat holds only 16 distinct points
    for s in (2, 6):
        count, holes = classify(d, s)
        if d == 5:
            bad += count  # a full rank-five layer still misses ambient targets
        else:
            bad += holes

print("Normalized obstructions not resolved by the 12-pair carry test:", bad)
if not bad:
    print("All four-free lifts with 18 equal-parity pairs excluded: among the "
          "10 distinct leftovers there is a parity-zero quartet (translate "
          "one parity to 0; otherwise the other nine columns define a binary "
          "code of dimension >=3 and distance >=5, violating Griesmer). "
          "Its carry is absorbed by 12 whole pairs, giving 4+24=28 terms.")
```
