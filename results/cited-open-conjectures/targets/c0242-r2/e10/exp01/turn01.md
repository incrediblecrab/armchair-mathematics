```python
from bisect import bisect_right
from collections import Counter, defaultdict
from math import comb, isqrt
from shutil import which

N = 8257
sieve = bytearray(b"\x01") * (N + 1)
sieve[:2] = b"\x00\x00"
for d in range(2, isqrt(N) + 1):
    if sieve[d]:
        sieve[d*d::d] = bytes((N - d*d)//d + 1)
primes = [p for p in range(N + 1) if sieve[p]]

pruned, active = [], []
stats = Counter()
groups = defaultdict(list)
fallback = []
for n in range(8193, 8257):
    if primes[bisect_right(primes, n + 1) - 1] >= n - 2:
        pruned.append(n)
        continue
    active.append(n)
    for a in range((n - 5)//2 + 1):
        stats["anchors"] += 1
        hi = bisect_right(primes, n - a)
        lo = max(bisect_right(primes, n//2), hi - 6)
        guaranteed = False
        for p in reversed(primes[lo:hi]):
            r = n - p
            # Visible residues are [a,r] union [0,r-a].
            distinct = min(r + 1, 2 * (r - a + 1))
            stats["prime branches"] += 1
            if distinct >= 5:
                groups[n, p].append(a)
            else:
                stats["unmatched branch excluded by Vandermonde alone"] += 1
            if a + p > n - a:
                guaranteed = True
                break
        if not guaranteed and hi - lo < 6:
            fallback.append((n, a, n - 2*a + 1))

widths = Counter()
for (n, p), anchors in groups.items():
    # Union of physical visible sites for all anchors in this group.
    width = 2 * (n - p - min(anchors) + 1)
    widths[width] += 1
print("Prime-bound rows:", pruned)
print("Rows requiring support search:", active)
print("Anchor accounting:", dict(stats))
print("Nontrivial (n,p) groups:", len(groups),
      "unmatched-anchor branches:", sum(map(len, groups.values())))
print("Grouped triple enumeration: total", sum(c * comb(w, 3) for w, c in widths.items()),
      "maximum group width", max(widths))
print("Whole-interval fallback anchors:", len(fallback),
      "width histogram:", dict(sorted(Counter(w for _, _, w in fallback).items())))
print("Available native compiler:", which("c++") or which("g++"))
```
