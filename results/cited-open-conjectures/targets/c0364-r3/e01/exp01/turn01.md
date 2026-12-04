```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, zip_longest

T = ((4, 3, 2, 1), (3, 3), (6, 4, 3, 2, 1))
B = {(p, q, j): ((1,) * p, (1,) * q, (2,) * j + (1,) * (p + q - 2*j))
     for p in range(1, 5) for q in range(1, 5) for j in range(min(p, q) + 1)}

def add(X, Y):
    return tuple(tuple(a+b for a, b in zip_longest(x, y, fillvalue=0))
                 for x, y in zip(X, Y))

def lr(X, M):
    lam, mu, nu = [tuple(M*x for x in part) for part in X]
    n, k = len(nu), len(mu)
    lam += (0,) * (n - len(lam))
    assert sum(nu) == sum(lam) + sum(mu) and all(a <= b for a, b in zip(lam, nu))
    zero = (0,) * k

    @cache
    def rows(i, used, prev):
        if i == n:
            return int(used == mu)
        width = nu[i] - lam[i]
        # At entry t of a right-to-left row, all its t's precede its (t-1)'s.
        caps = [mu[t] - used[t] if t == 0 else
                min(mu[t] - used[t], used[t-1] - used[t]) for t in range(k)]
        suffix = [0] * (k+1)
        for t in reversed(range(k)):
            suffix[t] = suffix[t+1] + caps[t]
        if suffix[0] < width:
            return 0
        # The last column with lower entry <= t may not extend beyond
        # the upper row's inner shape and its entries strictly below t in value.
        limits = ([lam[i-1] - lam[i] + sum(prev[:t]) for t in range(k)]
                  if i else [width] * k)
        row = [0] * k

        def fill(t, filled):
            if t == k:
                assert filled == width
                return rows(i+1, tuple(a+b for a, b in zip(used, row)), tuple(row))
            lo = max(0, width - filled - suffix[t+1])
            hi = min(caps[t], width - filled, limits[t] - filled)
            total = 0
            for row[t] in range(lo, hi+1):
                total += fill(t+1, filled+row[t])
            return total

        return fill(0, 0)

    result = rows(0, zero, zero)
    rows.cache_clear()
    return result

assert all(lr(b, 1) == 1 for b in B.values())
seed_counts = tuple(lr(T, m) for m in (1, 2, 3))
print("seed:", T, seed_counts, flush=True)
assert seed_counts == (3, 6, 10)

one = {key: add(T, b) for key, b in B.items()}
one_base = {X: lr(X, 1) for X in set(one.values())}
pairs = {}
pruned = set()
for a, b in combinations_with_replacement(B, 2):
    X = add(one[a], B[b])
    pairs.setdefault(X, (a, b))
    if one_base[one[a]] > 3 or one_base[one[b]] > 3:
        pruned.add(X)  # Translation by the other integral Pieri hive is injective.
two_base = {X: lr(X, 1) for X in pairs if X not in pruned}

for depth, total, base, recipe in (
    (1, len(one_base), one_base, {X: (key,) for key, X in one.items()}),
    (2, len(pairs), two_base, pairs),
):
    print("depth", depth, "distinct", total, "pruned", total-len(base),
          "evaluated base histogram", sorted(Counter(base.values()).items()), flush=True)
    hist = Counter()
    examples = {}
    for X, c in sorted(base.items()):
        assert c >= 3
        if c != 3:
            continue
        counts = (c, lr(X, 2), lr(X, 3))
        hist[counts] += 1
        examples.setdefault(counts, (recipe[X], X))
    print("stretch histogram:", sorted(hist.items()), flush=True)
    for counts, (keys, X) in examples.items():
        print("representative:", keys, X, counts, flush=True)
```
