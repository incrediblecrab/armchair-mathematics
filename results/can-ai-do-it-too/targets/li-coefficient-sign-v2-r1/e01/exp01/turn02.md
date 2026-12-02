REPORT:

**Problem 4.6 is false.** Take a hub and attach four disjoint paths with respectively \(15,12,2,1\) vertices outside the hub. This gives a 31-vertex tree whose hub is its only degree-4 vertex and has exactly one leaf neighbor. It realizes **all 6,842 integer partition types** of 31.

The exhaustive search found exactly three CPET spiders \(S(a,b,c,1)\) with \(a\ge b\ge c\ge2\) and \(22\le n\le43\):

| \(n\) | Arm lengths | Types realized / all types |
|---:|---|---:|
| 31 | \(15,12,2,1\) | 6,842 / 6,842 |
| 32 | \(16,12,2,1\) | 8,349 / 8,349 |
| 37 | \(21,12,2,1\) | 21,637 / 21,637 |

**Exact certificate.** For each type \((h,q_1,\ldots,q_k)\) in nonincreasing order, put \(h\) at the hub. The computation assigned every remaining part to an arm without exceeding its length. Each assignment specifies actual connected blocks: take the assigned segments consecutively from each arm tip. The unused prefixes meet at the hub and, together with it, have exactly \(h\) vertices. The following reproduces the certificate without external files:

```python
from functools import cache

def types(n, cap):
    if n == 0:
        yield ()
    for s in range(min(n, cap), 0, -1):
        for tail in types(n - s, s):
            yield (s,) + tail

def realized(p, arms):
    @cache
    def fit(i, free):
        if i == len(p):
            return True
        s = p[i]
        return any(fit(i + 1, free[:j] + (r - s,) + free[j+1:])
                   for j, r in enumerate(free) if r >= s)
    return fit(1, tuple(sorted(arms)))

for a, expected in [(15, 6842), (16, 8349), (21, 21637)]:
    arms = (a, 12, 2, 1)
    count = 0
    for p in types(1 + sum(arms), 1 + sum(arms)):
        assert realized(p, arms), (arms, p)
        count += 1
    assert count == expected
```

Of **1,458** spiders tested, **539** passed every uniform type, but only the three above passed every type with at most two distinct part sizes; none failed afterward. Fixing a largest part at the hub loses no realizations: if a smaller hub part worked, replacing the largest off-hub part by that smaller part on its arm only frees capacity. The 32-vertex example also refutes Problem 4.8’s proposed odd-order condition.
