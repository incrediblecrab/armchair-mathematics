```python
from collections import Counter
from itertools import combinations
from math import comb

n = 12
lam = tuple(range(22, -1, -2))
mu = (13,) + (11,) * 10 + (9,)
assert len(lam) == len(mu) == n and sum(lam) == sum(mu)
assert all(x - y >= 2 for x, y in zip(lam, lam[1:]))

# Multiplying the symmetrization by the Vandermonde gives the
# antisymmetrization of x^lam * product_{i<j}(x_i + t*x_j).
# The Schur coefficient is the coefficient of x^b in that alternant.
b = tuple(mu[i] + n - 1 - i for i in range(n))
rank = {v: j for j, v in enumerate(b)}
a = tuple(lam[i] + i for i in range(n))  # choose t*x_j everywhere
switches = comb(n, 2) - 52

# A switch (i,j) raises a[i] and lowers a[j]. The number of switches
# crossing a prefix cut equals the final exponent sum on that prefix
# minus its baseline sum. The largest possible final sum uses the
# largest entries of b, so cap is an upper bound, not an assumption.
cap = [sum(b[:i+1]) - sum(a[:i+1]) for i in range(n)]

# State: used target ranks, sources of open edges, switches started,
# inversions of the target ranks assigned so far.
states = Counter({(0, (), 0, 0): 1})
for i in range(n):
    nxt = Counter()
    for (used, opened, k, inv), count in states.items():
        sources = sorted(set(opened))
        for d in range(len(sources) + 1):
            # At most one edge from each source can end at this vertex.
            # Two open edges from the same source are indistinguishable.
            for ends in combinations(sources, d):
                rest = list(opened)
                for src in ends:
                    rest.remove(src)
                max_starts = min(n - 1 - i, switches - k, cap[i] - len(rest))
                for starts in range(max_starts + 1):
                    j = rank.get(a[i] - d + starts)
                    if j is None or used & (1 << j):
                        continue
                    key = (used | (1 << j), tuple(rest) + (i,) * starts,
                           k + starts, inv + (used >> (j + 1)).bit_count())
                    nxt[key] += count
    states = nxt

hist = Counter()
for (used, opened, k, inv), count in states.items():
    if used == (1 << n) - 1 and not opened and k == switches:
        hist[inv] += count

even = sum(c for inv, c in hist.items() if inv % 2 == 0)
odd = sum(c for inv, c in hist.items() if inv % 2 == 1)
print("baseline:", a, "target:", b, "switches:", switches)
print("counts by inversion number:", sorted(hist.items()))
print("even:", even, "odd:", odd, "Schur coefficient at t^52:", even - odd)
```
