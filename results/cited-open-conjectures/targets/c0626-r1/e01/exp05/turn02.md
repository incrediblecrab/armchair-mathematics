```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

# Reclassify the 0 or 1 survivors on each severely depleted C3 axis as
# markers. For e such axes, allow ALL projections of ALL m markers to
# C3^e, even ignoring the prescribed projections of reclassified terms.
# Find the fewest markers to set aside so the number of indexed subsets
# of the remainder with projection zero is NONZERO modulo 3.
def compositions(total, k):
    if k == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in compositions(total-i, k-1):
                yield (i,) + tail

def check(e):
    V = list(product(range(3), repeat=e))
    index = {v: i for i,v in enumerate(V)}
    minus = [[index[tuple((a-b) % 3 for a,b in zip(u,v))]
              for u in V] for v in V]

    def remove(c,i):
        return c[:i] + (c[i]-1,) + c[i+1:]

    @lru_cache(None)
    def profile(c):
        i = next((i for i,n in enumerate(c) if n), None)
        if i is None:
            return bytes([1]+[0]*(len(V)-1)), 0
        old, _ = profile(remove(c,i))
        counts = bytes((old[t]+old[s]) % 3 for t,s in enumerate(minus[i]))
        omissions = (0 if counts[0] else
                     1 + min(profile(remove(c,j))[1]
                             for j,n in enumerate(c) if n))
        return counts, omissions

    for h in range(e+1):
        m = 9+h
        # The retained axes have r deletions. Interpolating parity on
        # each rigid interval costs x+y degrees, and the zero-projection
        # indicator on C3^e costs another 2e. A face of dimension
        # > r+2e with nonzero subset count rules out a parity obstruction.
        r = 8-4*e+h
        stats = Counter(profile(c)[1] for c in compositions(m,len(V)))
        assert sum(stats.values()) == comb(m+len(V)-1,len(V)-1)
        print("e,m,r =", (e,m,r), "omissions:multisets =", sorted(stats.items()),
              "min face dimension =", m-max(stats), "degree bound =", r+2*e,
              flush=True)
    profile.cache_clear()

for e in range(3):
    check(e)
```
