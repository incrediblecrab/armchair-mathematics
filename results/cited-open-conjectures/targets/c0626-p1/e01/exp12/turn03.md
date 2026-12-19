```python
from itertools import product
from functools import reduce
from operator import xor
from collections import Counter
import numpy as np

subs = [tuple(j for j in range(7) if m >> j & 1) for m in range(128)]
subs = [s for s in subs if reduce(xor, (j+1 for j in s), 0) == 0]

def test(n, sizes):
    target = 9*n
    supports = set()
    for t in product(range(n), repeat=7):
        supports.add(frozenset((len(s), sum(t[j] for j in s) % n) for s in subs))
    minimal = []
    for p in sorted(supports, key=lambda p: (len(p), sorted(p))):
        if not any(q <= p for q in minimal):
            minimal.append(p)
    # Each retained monomial has integer coefficient 1, so this product
    # coefficient is a lower bound for the actual indexed count.
    unit = np.zeros((target+1,n), dtype=np.int64)
    unit[0,0] = 1
    stats = {b: [0, None, None, 0] for b in sizes}
    def visit(p, path, start):
        b = len(path)
        if b in stats:
            v = int(p[target,0])
            rec = stats[b]
            rec[0] += 1
            if rec[1] is None or v < rec[1]:
                rec[1:3] = [v, path]
            rec[3] += (v == 0)
        if b == max(sizes):
            return
        for i in range(start, len(minimal)):
            q = np.zeros_like(p)
            for d,r in minimal[i]:
                q[d:] += np.roll(p[:target+1-d], r, axis=1)
            visit(q, path+(i,), i)
    visit(unit, (), 0)
    print("modulus", n, "minimal full supports", len(minimal))
    for b,(count,least,path,miss) in stats.items():
        print("blocks", b, "support multisets", count, "minimum certified count",
              least, "zero coefficients", miss, "minimizer", path)
    return stats

test(2,(3,4,5))
test(3,(5,6,7))
s4 = test(4,(6,7,8))
if s4[8][1] > 0:
    print("Scaling certificate for every n=4q: discard the punctured block."
          " Among three templates the number of disjoint batches of q identical"
          " full blocks is at least ceil((10q-1-3(q-1))/q) >= 8."
          " Reduce their tags modulo 4, find a length-36 zero sum in 8 representatives,"
          " and repeat each representative's local subset in its entire batch."
          " The length becomes 36q and the cyclic sum is 0 modulo 4q.")
```
