```python
from itertools import permutations
from collections import Counter

# For a parent with fiber sensitivities A,B and children (a_i,b_i),
# A*B >= sum_{i in D(x)} a_i*b_i for every outer input x:
# the opposite endpoint of each edge in the star supplies the other factor.
# Test whether one such star hits every minimal accepting block at zero.
def analyze(n):
    xs = range(1 << n)
    ps = [[sum(((x >> i) & 1) << p[i] for i in range(n)) for x in xs]
          for p in permutations(range(n))]
    seen, hist, bad = set(), Counter(), []
    for g in range(2, 1 << (1 << n), 2):
        if g in seen:
            continue
        ones = [x for x in xs if g >> x & 1]
        seen.update(sum(1 << p[x] for x in ones) for p in ps)
        mins = [x for x in ones if not any(y != x and y & x == y for y in ones)]
        stars = [sum(1 << i for i in range(n)
                     if (g >> x ^ g >> (x ^ (1 << i))) & 1) for x in xs]
        covers = [d for d in stars if all(d & m for m in mins)]
        if covers:
            hist[min(d.bit_count() for d in covers)] += 1
        else:
            bad.append((hex(g), mins, sorted(set(stars))))
    print("arity", n, "single-star proofs by smallest covering-star size", dict(hist),
          "failures", len(bad), "examples", bad[:8])
for n in range(1,5):
    analyze(n)
```
