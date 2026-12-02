```python
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor

for m in (4, 5, 6):
    n = 1 << m
    variables = [1 << i for i in range(m)]
    monomials = [0] + variables + [a | b for a, b in combinations(variables, 2)]
    # Column x of the evaluation matrix for RM(2,m); its kernel is the quotient code.
    h = [sum(1 << j for j, t in enumerate(monomials) if (x & t) == t)
         for x in range(n)]

    # Flipping coordinate x adds h[x]. The constant monomial separates odd
    # and even layers, so only smaller layers of the same parity need removal.
    L1 = set(h)
    L2 = {a ^ b for a, b in combinations(h, 2)} - {0}
    L3 = {a ^ b ^ c for a, b, c in combinations(h, 3)} - L1
    L4 = {a ^ b ^ c ^ d for a, b, c, d in combinations(h, 4)} - L2 - {0}

    histogram = Counter(sum((s ^ g) in L3 for g in h) for s in L4)
    print(f"m={m}, layer sizes={[1, len(L1), len(L2), len(L3), len(L4)]}, "
          f"layer-4 inward count -> number of vertices: {dict(sorted(histogram.items()))}")
    for support in ((0, 1, 2, 3), (0, 1, 2, 4)):
        s = reduce(xor, (h[x] for x in support))
        assert s in L4
        inward = [x for x in range(n) if (s ^ h[x]) in L3]
        print(f"  support={support}, syndrome={s}, inward coordinates={inward}")

    # Independent spectral check: enumerate all nonzero quadratic evaluation
    # words in Gray-code order. A word of weight w gives eigenvalue n-2w.
    rows = [sum(1 << x for x in range(n) if (x & t) == t) for t in monomials]
    word, min_weight = 0, n
    for j in range(1, 1 << len(rows)):
        word ^= rows[(j & -j).bit_length() - 1]
        min_weight = min(min_weight, word.bit_count())
    print(f"  minimum nonzero evaluation weight={min_weight}, "
          f"theta1={n - 2*min_weight}, valency={n}")
```
