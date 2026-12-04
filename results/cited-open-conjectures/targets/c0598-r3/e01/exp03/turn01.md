```python
from math import gcd, isqrt
from collections import Counter
from sympy import primerange, primitive_root

K = 16
tested, rejected = Counter(), Counter()
fail = {k: [] for k in range(5, K + 1)}
example = None

for p in map(int, primerange(11, 4 * (K - 2)**2 + 1)):
    h = int(primitive_root(p))
    roots = [pow(h, e, p) for e in range(1, p - 1) if gcd(e, p - 1) == 1]
    smax = 1 + 2 * isqrt(p)
    full = (1 << p) - 2  # bits 1,...,p-1 are the nonzero multipliers a
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    directions = {g: [pow(g, j, p) for j in range(smax - 2)] for g in roots}

    for k in range(5, min(K, smax + 2) + 1):
        if p > 4 * (k - 2)**2:
            continue
        base = [((i + 1)//2, i//2) for i in range(k)]
        assert len(set(base)) == k
        ratios = set()
        for i, (x, y) in enumerate(base):
            for X, Y in base[i + 2:]:
                dx, dy = (X - x) % p, (Y - y) % p
                assert dx and dy
                ratios.add(dy * inv[dx] % p)
        assert len(ratios) <= k - 2
        # A nonconsecutive pair of unit-stair slope q acquires allowed
        # slope d precisely at multiplier a=d/q. Test all a in parallel.
        bad = [0] * p
        for d in range(1, p):
            for q in ratios:
                bad[d] |= 1 << (d * inv[q] % p)

        for g, seq in directions.items():
            blocked = 0
            for j, d in enumerate(seq):
                blocked |= bad[d]
                s = j + 3
                if s < max(4, k - 2):
                    continue
                tested[k] += 1
                good = full & ~blocked
                if not good:
                    fail[k].append((p, g, s))
                    continue
                rejected[k] += 1
                if k == 6 and example is None:
                    a = (good & -good).bit_length() - 1
                    P = [(x, y*a % p) for x, y in base]
                    slopes = set(seq[:s - 2]) | {0}
                    edges = [(i, j) for j, (X, Y) in enumerate(P)
                             for i, (x, y) in enumerate(P[:j])
                             if X == x or (Y-y)*inv[(X-x) % p] % p in slopes]
                    assert sorted(edges) == [(i, i+1) for i in range(k-1)]
                    example = (p, g, s, a, P, edges)

print("k   tuples(p,g,s)   staircase_rejections   no_staircase   largest_p_without_staircase")
for k in range(5, K + 1):
    f = fail[k]
    print(k, tested[k], rejected[k], len(f), max((p for p,g,s in f), default=None))
print("Explicit P6 certificate (p,g,s,a,vertices,induced edges by index):", example)
print("All k=6 staircase failures:", fail[6])
print("Failures across k by prime:", sorted(Counter(p for f in fail.values() for p,g,s in f).items()))
print("Distinct graphs needing a non-staircase path check:", len(set().union(*map(set, fail.values()))))
```
