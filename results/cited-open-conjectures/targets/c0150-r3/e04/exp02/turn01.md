```python
from math import comb

def mul(a, b, D):
    out = [0] * (D + 1)
    for i, x in enumerate(a[:D + 1]):
        if x:
            for j, y in enumerate(b[:D + 1 - i]):
                out[i + j] += x * y
    return out

def power(a, n, D):
    out = [1] + [0] * D
    a = a[:D + 1]
    while n:
        if n & 1:
            out = mul(out, a, D)
        n >>= 1
        if n:
            a = mul(a, a, D)
    return out

def shift(a, c, D):
    return [0] * c + a[:D + 1 - c]

def exclude_fixed(fixed):
    total = list(map(sum, zip(*fixed)))
    return [[x - y for x, y in zip(total, row)] for row in fixed]

def arms(k, K, positive_only):
    # Every arm costs at least 1, so at total weight <= 2m+K
    # no individual arm can cost more than K+1.
    D = K + 1
    fixed = []
    for c in range(D + 1):
        if positive_only and c == 0:
            fixed.append([0] * (D + 1))
            continue
        leaf = [1] * (D + 1)
        leaf[c] = 0
        fixed.append(shift(power(leaf, k, D - c), c, D))
    short = exclude_fixed(fixed)
    long = exclude_fixed([shift(row, s, D) for s, row in enumerate(short)])
    assert all(row[0] == 0 for row in short + long)
    return short, long

def count_pair(r, t, positive_only=False):
    K = r + 4
    tables = [arms(t + j, K, positive_only) for j in range(r + 1)]
    counts = [[0] * (K + 1) for _ in range(2)]
    for h in range(K + 1):
        budget = K - h
        products = [[1] + [0] * budget for _ in range(2)]
        for j, (short, long) in enumerate(tables):
            factors = (long[h], short[h]) if j % 2 == 0 else (short[h], long[h])
            for side, row in enumerate(factors):
                # Strip one compulsory unit of weight from each arm.
                factor = power(row[1:], comb(r, j), budget)
                products[side] = mul(products[side], factor, budget)
        for side, row in enumerate(products):
            for i, x in enumerate(row):
                counts[side][h + i] += x
    return counts

print("r t order first_weight first_gap E F matches_prediction")
for r in (4, 6, 8, 10, 12, 16, 20, 24):
    m = 2 ** (r - 1)
    for t in (r + 2, r + 3, r + 4, r + 100):
        a, b = count_pair(r, t)
        diff = [x - y for x, y in zip(a, b)]
        i = next((i for i, x in enumerate(diff) if x), None)
        first = None if i is None else (2 * m + i, diff[i])
        E, F = diff[-2:]
        expected = ((0, 1 - m) if t == r + 2 else
                    (1, t + 1 - r - int(t == r + 3)))
        print(r, t, 1 + m * (2*t + r + 3), first, E, F,
              not any(diff[:-2]) and (E, F) == expected, flush=True)
        if r == 4:
            print("  exact counts (A long, B long) at d and d+1:",
                  list(zip(a[-2:], b[-2:])))
        if t == r + 2 and r in (4, 6, 8):
            p, s = count_pair(r, t, positive_only=True)
            pos = [x - y for x, y in zip(p[-2:], s[-2:])]
            print("  boundary contributions at d,d+1: all parents positive",
                  pos, "; at least one zero parent", [E-pos[0], F-pos[1]])
```
