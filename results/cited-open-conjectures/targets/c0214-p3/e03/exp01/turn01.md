```python
from fractions import Fraction
from math import comb, lcm

n = 10
N = 1 << n
stride = n + 1
D = lcm(*range(1, 56))
parts = [tuple(k for k in range(n, 0, -1) if s & (1 << (k - 1)))
         for s in range(N)]
mask = [sum(((1 << k) - 1) << (i * stride + i) for i, k in enumerate(p))
        for p in parts]
index = {x: s for s, x in enumerate(mask)}
rank = list(map(sum, parts))

# For any comparable pair, inserting its difference in row-major order
# stays within the strict diagrams and gives exactly one path in this sweep.
edges = []
for i in range(n):
    for j in range(i, n):
        b = 1 << (i * stride + j)
        for s, x in enumerate(mask):
            if not (x & b) and (x | b) in index:
                edges.append((s, index[x | b]))

def connected(x):
    seen = x & -x
    while True:
        grown = seen | (x & ((seen << 1) | (seen >> 1) |
                             (seen << stride) | (seen >> stride)))
        if grown == seen:
            return seen == x
        seen = grown

def independent_check(lam, mu, chains):
    # Build order ideals directly from the skew cells and their row/column
    # comparisons, without using strict partitions or the cover sweep.
    def diagram(p):
        return {(i, j) for i, k in enumerate(p) for j in range(i, i + k)}

    cells = sorted(diagram(lam) - diagram(mu))
    d = len(cells)
    bits = {c: 1 << h for h, c in enumerate(cells)}
    ideals = [0]
    for i, j in cells:
        need = bits.get((i - 1, j), 0) | bits.get((i, j - 1), 0)
        ideals += [a | bits[i, j] for a in ideals if (a & need) == need]

    below = [[h for h, a in enumerate(ideals) if (a & b) == a] for b in ideals]
    top = ideals.index((1 << d) - 1)
    f = [int(a == 0) for a in ideals]
    vals = [f[top]]
    for t in range(1, d + 2):
        # The cells with entries below the largest allowed label form an ideal.
        f = [sum(f[h] for h in sub) for sub in below]
        vals.append(f[top])

    col = vals
    diffs = []
    for j in range(1, d + 1):
        col = [b - a for a, b in zip(col, col[1:])]
        diffs.append(col[0])
    assert col[0] == col[1] and tuple(diffs) == chains
    linear = sum(Fraction(c if j % 2 else -c, j)
                 for j, c in enumerate(diffs, 1))
    return linear, vals[2]

stats = {k: dict(empty=0, disconnected=0, positive=0, zero=0, negative=0)
         for k in (9, 10)}
best = {9: None, 10: None}
ties = {9: 0, 10: 0}

for m, inner in enumerate(mask):
    supers = [s for s, x in enumerate(mask) if (x & inner) == inner]
    pos = {s: h for h, s in enumerate(supers)}
    sweep = [(pos[a], pos[b]) for a, b in edges if a in pos]
    v = [int(s == m) for s in supers]
    scaled = [0] * len(v)
    history = []
    for j in range(1, 55 - rank[m] + 1):
        w = v.copy()
        for a, b in sweep:
            w[b] += w[a]
        v = [y - x for x, y in zip(v, w)]
        if j == 1:
            assert v == [int(s != m) for s in supers]
        history.append(v)
        weight = (D // j) * (1 if j % 2 else -1)
        scaled = [x + weight * y for x, y in zip(scaled, v)]

    for h, s in enumerate(supers):
        k = s.bit_length()
        if k not in stats:
            continue
        a = scaled[h]
        if s == m:
            assert a == 0
            stats[k]["empty"] += 1
        elif not connected(mask[s] ^ inner):
            assert a == 0
            stats[k]["disconnected"] += 1
        else:
            stats[k]["negative" if a < 0 else "positive" if a > 0 else "zero"] += 1
            if best[k] is None or a < best[k][0]:
                d = rank[s] - rank[m]
                best[k] = (a, s, m, tuple(row[h] for row in history[:d]))
                ties[k] = 1
            elif a == best[k][0]:
                ties[k] += 1

print("D =", D)
for k in (9, 10):
    counts = stats[k]
    total = sum(counts.values())
    assert total == comb(2*k + 1, k) - comb(2*k - 1, k - 1)
    a, s, m, chains = best[k]
    checked, omega2 = independent_check(parts[s], parts[m], chains)
    assert checked == Fraction(a, D)
    print("largest outer part:", k, "intervals including empty:", total,
          "nonempty:", total - counts["empty"], counts)
    print("least connected [t]Omega:", checked, "lambda:", parts[s],
          "mu:", parts[m], "minimizers:", ties[k],
          "independent Omega(2):", omega2, "verified differences:", len(chains))
    if a < 0:
        print("C_1 through C_d:", chains, "reduced signed sum:", checked)
```
