```python
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from random import Random

# Point (x,y) and shift (a,b) have indices 5*x+y and 5*a+b.
D = [(x, y) for y in range(5) for x in ((0, 2, 3) if y == 0 else (0, 1, 3))]
translates = [
    [5 * ((x + a) % 7) + (y + b) % 5 for x, y in D]
    for a in range(7) for b in range(5)
]
masks = [sum(1 << i for i in T) for T in translates]
assert len(set(masks)) == 35 and all(m.bit_count() == 15 for m in masks)

def rank(columns):
    pivots = [0] * 15
    for v in columns:
        while v:
            i = v.bit_length() - 1
            if not pivots[i]:
                pivots[i] = v
                break
            v ^= pivots[i]
    return sum(bool(p) for p in pivots)

def basis_search():
    rng = Random(350715)
    top = (1 << 4) | (1 << 9) | (1 << 14)
    # Rotate each 5-bit block independently, making vertical shifts equivariant.
    def rotate(v):
        return ((v & ~top) << 1) | ((v & top) >> 4)

    parity_targets = (1, 2, 4, 5, 7, 3, 6)
    for trial in range(1, 30001):
        seeds, cols = [], []
        for target in parity_targets:
            v = rng.getrandbits(15)
            for j in range(3):
                parity = ((v >> (5*j)) & 31).bit_count() & 1
                v ^= (parity ^ ((target >> j) & 1)) << (5*j)
            seeds.append(v)
            for _ in range(5):
                cols.append(v)
                v = rotate(v)
        if all(rank(cols[i] for i in T) == 15 for T in translates[::5]):
            ranks = Counter(rank(cols[i] for i in T) for T in translates)
            assert ranks == {15: 35}
            return trial, seeds, dict(ranks)
    return "No basis found in 30000 trials; not an impossibility certificate."

with ThreadPoolExecutor(max_workers=1) as executor:
    basis = executor.submit(basis_search)
    signatures = {}
    for t, mask in enumerate(masks):
        bit = 1 << t
        X = mask
        while True:
            signatures[X] = signatures.get(X, 0) | bit
            if not X:
                break
            X = (X - 1) & mask

    weights = Counter(signatures.values())
    visits = sum(q.bit_count() * w for q, w in weights.items())
    star_sizes = [sum(w for q, w in weights.items() if q >> t & 1) for t in range(35)]
    assert visits == 35 * 32768 and set(star_sizes) == {32768}
    tail3 = sum(w for q, w in weights.items() if q & 1 and q.bit_count() >= 3)
    print("visits, distinct omissions, distinct signatures:", visits, len(signatures), len(weights))
    print("star size, >=3-witness count in star, exact tau_3:",
          star_sizes[0], tail3, Fraction(tail3, star_sizes[0]))

    # A pure signature lies within one horizontal-shift class {a} x Z/5.
    # Pure signatures used by a clique must all lie in the same class.
    pure = [[0] * 32 for _ in range(7)]
    mixed = 0
    for q, w in weights.items():
        a = (q.bit_length() - 1) // 5
        if q & ~(31 << (5*a)):
            mixed += w
        else:
            pure[a][q >> (5*a)] += w
    assert all(row == pure[0] for row in pure)

    # A clique containing a singleton signature lies in its shift's star.
    # Otherwise count all mixed omissions, and at most one side of each
    # complementary pair of pure signatures in the one possible pure class.
    row = [w if m.bit_count() >= 2 else 0 for m, w in enumerate(pure[0])]
    paired_bound = sum(max(row[m], row[31 ^ m]) for m in range(16))
    upper = max(star_sizes[0], mixed + paired_bound)
    print("pure weights for class a=0, indexed by 5-bit signature:", pure[0])
    print("mixed omissions, pure complement-pair bound, singleton-free upper:",
          mixed, paired_bound, mixed + paired_bound)
    print("unrestricted clique lower, upper:", star_sizes[0], upper)
    print("global binary basis (trial, seeds for (x,0), all-translate rank histogram):",
          basis.result())
```
