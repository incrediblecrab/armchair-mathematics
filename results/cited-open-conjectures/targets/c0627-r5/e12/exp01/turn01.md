```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod
import numpy as np

# Encode x in C4^5 as low five parity bits and high five carry bits.
G = np.arange(1024, dtype=np.intp)
add = (G[:, None] ^ G[None, :]) ^ (((G[:, None] & G[None, :]) & 31) << 5)
neg = G ^ ((G & 31) << 5)
assert np.all(add[G, neg] == 0)

basis = (0, 1, 2, 4, 8, 16)
classes = defaultdict(list)
for p, q in combinations(sorted(set(range(32)) - set(basis)), 2):
    # The two affine dependencies with last two coordinates (1,0) and (0,1).
    a = 64 | (p << 1) | int(p.bit_count() % 2 == 0)
    b = 128 | (q << 1) | int(q.bit_count() % 2 == 0)
    typ = tuple(sorted(((a & ~b).bit_count(), (b & ~a).bit_count(),
                        (a & b).bit_count())))
    classes[typ].append((p, q))
print("type: (number of normalized parity pairs, representative)")
print({t: (len(v), v[0]) for t, v in sorted(classes.items())})

# Exact indexed N_L^x for the six basis triples. For fixed x the
# multiplicities at e_1,...,e_5 are uniquely its five base-4 coordinates.
C = (1, 3, 3, 1)
base = np.zeros((1024, 25), dtype=np.int32)
for x in range(1024):
    digits = [((x >> i) & 1) + 2*((x >> (5+i)) & 1) for i in range(5)]
    s, w = sum(digits), prod(C[d] for d in digits)
    for z in range(4):
        base[x, s+z] = w*C[z]

def append_triple(A, g):
    B = A.copy()
    for n, back in ((1, neg[g]), (2, add[g, g]), (3, g)):
        B[:, n:] += C[n] * A[add[back], :-n]
    return B

for t, pairs in sorted(classes.items()):
    p, q = pairs[0]
    parity = basis + (p, q)
    xor = [0]*256
    for m in range(1, 256):
        bit = m & -m
        xor[m] = xor[m ^ bit] ^ parity[bit.bit_length()-1]
    widths = [len({xor[m] for m in range(256) if m.bit_count() == l})
              for l in range(9)]
    stages, remaining, one_sizes, full_on_misses = Counter(), [], [], Counter()
    bounds = []
    for u in range(32):
        A = append_triple(base, p | (u << 5))
        for v in range(32):
            B = append_triple(A, q | (v << 5))
            minima = B[:, 9:21].min(axis=0)
            # j=0 has fixed target zero. For j>=1 each indexed extra
            # subset has at least the minimum number of packet completions.
            lb = int(B[0, 20]) + sum(comb(11, j)*int(minima[11-j])
                                     for j in range(1, 12))
            bounds.append(lb)
            if B[0, 20]:
                stages["packet20"] += 1
            elif B[0, 4]:
                stages["packet4"] += 1
            elif lb:
                stages["uniform_completion"] += 1
                full_on_misses[tuple(l for l in range(9, 20)
                                     if minima[l-9] > 0)] += 1
            else:
                stages["needs_extras_search"] += 1
                remaining.append((u, v))
                one_sizes.append(int(np.count_nonzero((B[neg, 3] == 0) &
                                                      (B[neg, 19] == 0))))
    assert int(B.sum()) == 2**24
    assert np.array_equal(B.sum(axis=0), [comb(24, l) for l in range(25)])
    print("type", t, "parity layer sizes", widths, "stages", dict(stages),
          "indexed lower bound range", (min(bounds), max(bounds)),
          "example unresolved lifts", remaining[:5],
          "allowed single-extra sizes", (min(one_sizes), max(one_sizes)) if one_sizes else None,
          "most common full-layer profiles after packet misses", full_on_misses.most_common(3),
          flush=True)
```
