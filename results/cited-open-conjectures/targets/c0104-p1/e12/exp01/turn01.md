```python
from collections import Counter, defaultdict
from functools import lru_cache
from importlib.util import find_spec
from itertools import combinations, groupby
from math import prod
from shutil import which

print("Polynomial arithmetic available:",
      {p: find_spec(p) is not None for p in ("flint", "numba")},
      "C++ compiler:", which("c++"), flush=True)

def compositions(n):
    if n == 0:
        yield ()
    for i in range(1, n + 1):
        for rest in compositions(n - i):
            yield (i,) + rest

def chambers(s):
    for mult in compositions(s):  # multiplicities in increasing mark order
        ell = len(mult)
        for d in range(5, 6 + ell):
            for cols in combinations(range(d - 1), 4):
                J = cols + (d - 1,)
                free = set(range(d)) - set(J)
                for tied in combinations(cols, ell - len(free)):
                    H = tuple(sorted(free.union(tied)))
                    if all(sum(j > h for j in J) >= m for h, m in zip(H, mult)):
                        yield J, H, mult

@lru_cache(None)
def transitions(k, eligible, m):
    result = []
    for cols in combinations(eligible, m):
        # Equal marks choose an unordered set; no column is visited twice.
        for u in range(m + 1):
            for inc in combinations(cols, u):
                stay = prod(-k[i] for i in cols if i not in inc)
                if stay:
                    end = list(k)
                    for i in inc:
                        end[i] += 1
                    result.append((tuple(end), stay, inc))
    return tuple(result)

@lru_cache(65536)
def terminal(J, k, three):
    v, w = 1, 0
    for b in range(len(J)):
        for a in range(b):
            d = J[b] - J[a]
            f = d + k[b] - k[a]
            # w is the derivative in direction J, including at a collision.
            if three:
                w = w * f + v * d
            v *= f
    return w if three else v

def group(J, H, mult, three):
    dp = {(0,) * len(J): 1}
    for h, m in reversed(tuple(zip(H, mult))):
        eligible = tuple(i for i, j in enumerate(J) if j > h)
        new = defaultdict(int)
        for k, weight in dp.items():
            f = tuple(j - h + ki for j, ki in zip(J, k))
            for end, stay, inc in transitions(k, eligible, m):
                z = weight * stay
                for i in inc:
                    z *= f[i]
                new[end] += z
        dp = new
    return sum(weight * terminal(J, k, three) for k, weight in dp.items())

assert group((2, 3, 4), (1, 2), (2, 2), False) == 212

for s in (3, 4):
    stats = Counter()
    best = None
    bad_basis = None
    bad_value = None
    for J0, H0, mult in chambers(s):
        stats["chambers"] += 1
        stats["with_mark_column_tie"] += bool(set(J0) & set(H0))
        stats["with_repeated_mark"] += max(mult) > 1
        # First test the diagonal of each gap orthant: every strict gap = 1+t.
        # The extra sample checks the total-degree bound by a vanishing difference.
        degree = 10 + s
        values = []
        for t in range(degree + 2):
            J = tuple(1 + (t + 1) * j for j in J0)
            H = tuple(1 + (t + 1) * h for h in H0)
            v = group(J, H, mult, s == 3)
            values.append(v)
            stats["values"] += 1
            if best is None or v < best[0]:
                best = (v, J, H, mult)
            if v < 0 and bad_value is None:
                bad_value = (v, J, H, mult)
        for q in range(degree + 1):
            c = values[0]
            stats["Newton_positive" if c > 0 else
                  "Newton_negative" if c < 0 else "Newton_zero"] += 1
            if c < 0 and bad_basis is None:
                bad_basis = (J0, H0, mult, q, c)
            values = [b - a for a, b in zip(values, values[1:])]
        assert values == [0]
    print("marks", s, dict(stats), "minimum", best,
          "first negative diagonal coordinate", bad_basis,
          "first negative group value", bad_value, flush=True)
```
