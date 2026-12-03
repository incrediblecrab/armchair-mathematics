```python
from collections import Counter

def packing_at_zero(f, n):
    best = [0] * (1 << n)
    for m in range(1, 1 << n):
        i = m & -m
        best[m] = best[m ^ i]
        r = m ^ i
        while True:
            a = r | i
            if (f >> a) & 1:
                best[m] = max(best[m], 1 + best[m ^ a])
            if not r:
                break
            r = (r - 1) & (m ^ i)
    return best[-1]

def weighted_hit(f, n, b):
    rows = [set(), set()]
    for x in range(1 << n):
        y = (f >> x) & 1
        D = sum(1 << i for i in range(n)
                if ((f >> (x ^ (1 << i))) & 1) != y)
        z, o = (D & ~x).bit_count(), (D & x).bit_count()
        if (z if y == 0 else o)**2 >= b:
            return False
        rows[y].add((z, o))
    # Every lower bound z1/(sqrt(b)-o1) must be strictly below
    # every upper bound (sqrt(b)-z0)/o0. Denominators are positive.
    for z0, o0 in rows[0]:
        for z1, o1 in rows[1]:
            if o0 and z1:
                h = b + z0*o1 - o0*z1
                if h <= 0 or h*h <= b*(z0+o1)**2:
                    return False
    return True

for n in range(5):
    counts, hits = Counter(), []
    for f in range(0, 1 << (1 << n), 2):
        b = packing_at_zero(f, n)
        counts[b] += 1
        if weighted_hit(f, n, b):
            hits.append((hex(f), b))
    print("arity", n, "counts by b", dict(sorted(counts.items())), "hits", hits)
```
