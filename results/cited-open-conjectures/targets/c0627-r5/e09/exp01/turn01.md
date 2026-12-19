```python
from itertools import combinations_with_replacement
from collections import Counter

# Peel off every disjoint packet of 27 identical terms, zeros included.
# Write the residual axis capacities as s_i <= 26-d_i. Then
# sum(d_i) = sum(s_i) + z - (135-27*m), where z is the residual zero count.
# First test rho=h=0 using any number of packets and matched triples per axis.
miss = {}
for b in range(41):
    lengths = sum(1 << (6*j) for j in range(b+1))
    miss[b] = []
    for z in range(27):
        with_z = (lengths * 0)  # Boolean sumset, not integer multiplication
        for u in range(z+1):
            with_z |= lengths << u
        for m in range(5):  # m >= 5 wins using packets alone
            if not any((with_z >> (135-27*j)) & 1 for j in range(m+1)):
                miss[b].append((m,z))

hist = Counter()
by_zero = Counter()
examples = {}
for s in combinations_with_replacement(range(27), 5):
    S = sum(s)
    b = sum(x//3 for x in s)
    for m,z in miss[b]:
        D = S + z - (135-27*m)
        if 0 <= D <= 130-S:
            hist[m,D] += 1
            by_zero[m,z] += 1
            examples.setdefault(m,(s,z,D))
print("feasible coarse misses (sorted smaller capacities, residual zeros, total deficit)")
print("by (packet count, deficit):", sorted(hist.items()))
print("by (packet count, zero count):", sorted(by_zero.items()))
print("examples:", examples)
```
