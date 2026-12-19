```python
from itertools import combinations
from collections import Counter
import time

# Independent enumeration: normalize column 1, then split on column 2.
# In EACH class the rows are five-bit words on columns 3..7.
# Column set {1,2} plus ANY three of 3..7 is heavy. Thus on each
# three-bit projection at most one matched pair is allowed across BOTH
# classes combined. Enumerate the possible classes separately as multisets.
start = time.monotonic()
triples = list(combinations(range(5), 3))
def project(x, t):
    return sum(((x >> j) & 1) << i for i, j in enumerate(t))

# One 16-bit lane per projection. Low eight bits give the eight bins.
mark = [sum(1 << (16*i + project(x,t)) for i,t in enumerate(triples))
        for x in range(32)]
ones = sum(1 << (16*i) for i in range(10))
def nonzero_lanes(x):
    return ((x + 255*ones) & (256*ones)) >> 8

profiles = [Counter() for _ in range(11)]
def visit(n, least, odd, matched):
    profiles[n][matched] += 1
    if n == 10:
        return
    for x in range(least, 32):  # equality permits repeated rows
        # A bin with odd old occupancy acquires one more disjoint pair.
        new = nonzero_lanes(odd & mark[x])
        if not (matched & new):
            visit(n+1, x, odd ^ mark[x], matched | new)

# Translating within a class preserves all its projection occupancies,
# so every possible profile has a representative containing 00000.
visit(1, 0, mark[0], 0)
for n in range(3, 11):
    print("class size", n, "zero-containing multisets", sum(profiles[n].values()),
          "profile sizes", dict(sorted(Counter(
              {k:sum(v for m,v in profiles[n].items() if m.bit_count()==k)
               for k in {m.bit_count() for m in profiles[n]}}).items())))

# A projection has 8 bins; at most one matched pair implies size <=10.
# Therefore these are all possible splits of 13, including repetitions.
for a in range(7,11):
    b = 13-a
    pairs = [(m,n) for m in profiles[a] for n in profiles[b] if not m & n]
    print("split", (a,b), "compatible profile pairs", len(pairs),
          "compatible zero-containing multiset pairs",
          sum(profiles[a][m]*profiles[b][n] for m,n in pairs))
print("seconds", round(time.monotonic()-start,2))
```
