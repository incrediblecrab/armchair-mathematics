```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb, lcm, prod

w = 9
parts = [tuple(j for j in range(w, 0, -1) if s & (1 << (j-1)))
         for s in range(1 << w)]
cells = [1 << (w*r+c) for r in range(w) for c in range(r, w)]
shape = [sum(1 << (w*r+c) for r, a in enumerate(p) for c in range(r, r+a))
         for p in parts]
index = {g: i for i, g in enumerate(shape)}
assert len(index) == 512 and shape[-1].bit_count() == 45

# Adding the cells of any ideal difference in row-major order gives exactly one path.
edges = [(i, index[g | b]) for b in cells for i, g in enumerate(shape)
         if not (g & b) and (g | b) in index]
D = lcm(*range(1, 46))
left = sum(1 << (w*r) for r in range(w))
right = left << (w-1)

@cache
def connected(g):
    x = g & -g
    while True:
        y = x | (g & (((x & ~left) >> 1) | ((x & ~right) << 1) |
                      (x >> w) | (x << w)))
        if y == x:
            return x == g
        x = y

stats = Counter()
min_by_width = {}
negative = closest = None
for i, a in enumerate(shape):
    sup = [j for j, b in enumerate(shape) if (a & b) == a]
    legal = [(u, v) for u, v in edges if (shape[u] & a) == a]
    x = [0]*512
    x[i] = 1
    lognum = [0]*512
    for k in range(1, 46-a.bit_count()):
        y = x.copy()
        for u, v in legal:
            y[v] += y[u]
        x = [s-r for s, r in zip(y, x)]  # row i of (Z-I)^k
        if k == 1:
            assert x == [int(i != j and (a & b) == a) for j, b in enumerate(shape)]
        factor = (1 if k % 2 else -1) * (D // k)
        for j in sup:
            lognum[j] += factor*x[j]

    if i == 0:
        for h in range(1, w+1):
            core = (1 << h)-1
            expected = prod(Fraction(r+c-2, r+c-1)
                            for r in range(1, h+1) for c in range(r, h+1)
                            if (r, c) != (1, 1))
            assert Fraction(lognum[core], D) == expected

    for j in sup:
        if j == i:
            assert lognum[j] == 0
            continue
        skew = shape[j] ^ a
        n = skew.bit_count()
        q = lognum[j]
        conn = connected(skew)
        stats[("16-45" if n >= 16 else "1-15",
               "connected" if conn else "disconnected",
               "negative" if q < 0 else "positive" if q > 0 else "zero")] += 1
        if not conn:
            assert q == 0
        if conn:
            h = parts[j][0]
            min_by_width[h] = min(q, min_by_width.get(h, q))
        if q < 0:
            rec = (n, q, i, j)
            if negative is None or rec < negative:
                negative = rec
        if conn and n >= 16 and q > 0:
            rec = (q, n, i, j)
            if closest is None or rec < closest:
                closest = rec

pairs = sum(stats.values()) + 512
# Nested pairs are also the three-label fillings of the full shifted staircase.
assert pairs == prod(Fraction(r+c+1, r+c-1)
                     for r in range(1, w+1) for c in range(r, w+1))
print("containment pairs including equality:", pairs, "diagonal:", 512)
print("sign counts:", sorted(stats.items()))
print("connected minimum linear coefficient by exact outer width:",
      [(h, str(Fraction(q, D))) for h, q in sorted(min_by_width.items())])

if negative is not None:
    n, q, i, j = negative
else:
    q, n, i, j = closest
print("smallest-area negative" if negative else "minimum positive, connected, 16-45 cells",
      "mu =", parts[i], "lambda =", parts[j], "area =", n, "[t] =", Fraction(q, D))

# Independent check on that pair, using only row/column comparisons of its cells.
pos = [divmod(b.bit_length()-1, w) for b in cells if b & (shape[j] ^ shape[i])]
pred = [sum(1 << u for u, (r, c) in enumerate(pos)
            if (r == R and c < C) or (c == C and r < R)) for R, C in pos]
layer = {0: Counter({(-1, 0): 1})}
for _ in range(n):
    nxt = defaultdict(Counter)
    for s, counts in layer.items():
        for v, need in enumerate(pred):
            bit = 1 << v
            if (bit & s) or (need & ~s):
                continue
            out = nxt[s | bit]
            for (last, d), count in counts.items():
                out[v, d + (last > v)] += count
    layer = nxt
desc = [0]*n
for (_, d), count in layer[(1 << n)-1].items():
    desc[d] += count
check = sum(Fraction((-1)**d * z, n * comb(n-1, d)) for d, z in enumerate(desc))
assert check == Fraction(q, D)
print("independent descent check:", check)
if negative:
    vals = [sum(z * comb(t+n-1-d, n) for d, z in enumerate(desc)) for t in range(n+1)]
    chains = []
    for k in range(1, n+1):
        vals = [b-a for a, b in zip(vals, vals[1:])]
        chains.append(vals[0])
    assert sum(Fraction((-1)**(k-1)*z, k) for k, z in enumerate(chains, 1)) == check
    print("descent counts d_0,...,d_(n-1):", desc)
    print("strict-chain counts k=1,...,n:", chains)
```
