```python
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb
import numpy as np

# Encode g = low + 2*high coordinatewise as low | (high << 5).
P = (0, 1, 2, 3, 16, 20, 24, 28)
print("Distinct parity sums of five different packets:",
      len({reduce(xor, a) for a in combinations(P, 5)}), "of 32")

# Enumerate all packet multiplicity profiles once, retaining indexed counts.
x = np.indices((4,) * 8, dtype=np.int32).reshape(8, -1)
length = x.sum(axis=0)
g = np.zeros(x.shape[1], dtype=np.int32)
weight = np.ones(x.shape[1], dtype=np.int64)
for n, p in zip(x, P):
    term = np.array([0, p, p << 5, p ^ (p << 5)], dtype=np.int32)[n]
    g = g ^ term ^ (((g & term) & 31) << 5)
    weight *= np.array([1, 3, 3, 1])[n]

# Adding 2u or 2v to a corner shifts the sum only for odd corner counts.
base = np.zeros((2, 2, 25, 1024), dtype=np.int64)
np.add.at(base, (x[3] % 2, x[7] % 2, length, g), weight)
ids = np.arange(1024)
expected = np.array([comb(24, j) for j in range(25)])
packet_hits = Counter()
first_full = Counter()
min_support = np.full(25, 1024)
min_N15 = comb(24, 15)
min_bound = comb(35, 20)

for u in range(32):
    for v in range(32):
        N = (base[0, 0] + base[1, 0][:, ids ^ (u << 5)]
             + base[0, 1][:, ids ^ (v << 5)]
             + base[1, 1][:, ids ^ ((u ^ v) << 5)])
        assert np.array_equal(N.sum(axis=1), expected)
        support = np.count_nonzero(N, axis=1)
        min_support = np.minimum(min_support, support)
        packet_hits[bool(N[4, 0]), bool(N[20, 0])] += 1
        first_full[next((i for i in range(12) if support[20-i] == 1024),
                        None)] += 1
        min_N15 = min(min_N15, int(N[15].min()))

        # For each indexed i-subset of extras, its negative sum needs
        # at least min_g N[20-i,g] packet completions. Splits are disjoint.
        bound = int(N[20, 0]) + sum(
            comb(11, i) * int(N[20-i].min()) for i in range(1, 12))
        min_bound = min(min_bound, bound)

print("Packet-only (4-hit, 20-hit) histogram:", dict(packet_hits))
print("First i with full D_(20-i), histogram:", dict(first_full))
print("Minimum |D_(20-i)| over lifts, i=0..11:", min_support[20:8:-1].tolist())
print("Minimum indexed 15-packet-term completions over all lifts and targets:", min_N15)
print("Uniform lower bound on unrestricted indexed N20 for eleven arbitrary extras:", min_bound)
```
