```python
from itertools import product
from math import comb, prod
from collections import Counter

# Fix selector-one counts (0,u,v,w) = (20,20,10,0).
# Their first-five-coordinate sum is 5*s mod 25, s = 4*u + 2*v mod 5.
marks = (20, 20, 10, 0)
mark_weight = prod(comb(c, x) for c, x in zip((24, 24, 24, 2), marks))
assert sum(marks) == 50

# W[n][h]: indexed choices at one axis, with n terms and upper count h mod 5.
W = []
for n in range(49):
    row = [0]*5
    for upper in range(max(0, n-24), min(24, n)+1):
        row[upper % 5] += comb(24, upper)*comb(24, n-upper)
    assert sum(row) == comb(48, n)
    W.append(row)

margin_hist = Counter()
worst = None
example = None
for t in product(range(5), repeat=4):
    r = tuple((-5*x) % 25 for x in t)
    # Mark height is divisible by 5, so the origin upper count in [0,4] is zero.
    n0 = (-sum(r)) % 25
    counts = [0]*5
    margins = [0]*5
    for bits in product(range(2), repeat=4):
        ns = tuple(x+25*b for x, b in zip(r, bits))
        if n0 + sum(ns) != 100:
            continue
        dp = [comb(24, n0), 0, 0, 0, 0]
        for n in ns:
            dp = [sum(dp[(h-j) % 5]*W[n][j] for j in range(5))
                  for h in range(5)]
        assert sum(dp) == comb(24, n0)*prod(comb(48, n) for n in ns)
        for z in range(5):
            ways = dp[-z % 5]
            counts[z] += ways
            margins[z] += int(ways > 0)

        # Concrete independent labels u=e1, v=e2, w=e3 in the first five coordinates.
        if t == (4, 2, 0, 0) and example is None:
            ranges = [range(max(0, n-24), min(24, n)+1) for n in ns]
            upper = next(x for x in product(*ranges) if sum(x) % 5 == 0)
            lower = tuple(n-x for n, x in zip(ns, upper))
            sums = (20+ns[0], 10+ns[1], ns[2], ns[3], 5*sum(upper), 50)
            assert all(x % 25 == 0 for x in sums)
            assert n0 + sum(lower) + sum(upper) + sum(marks) == 150
            example = (n0, lower, upper, marks, sums)

    for z in range(5):
        s = t + (z,)
        margin_hist[margins[z]] += 1
        if any(s):  # independence implies s != 0
            entry = (mark_weight*counts[z], s)
            if worst is None or entry < worst:
                worst = entry

print("Compressed sums tested:", sum(margin_hist.values()))
print("Feasible axis-margin choices per sum -> frequency:", sorted(margin_hist.items()))
print("Minimum indexed witnesses using the fixed mark profile over nonzero s; argmin:", worst)
print("Example (origin lower, axis lowers, axis uppers, marks, integer coordinate sums):", example)
```
