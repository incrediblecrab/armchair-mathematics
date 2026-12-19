```python
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
import numpy as np

alphas = ((6, 4, 1), (7, 5, 2))
betas = [p for r in (3, 4) for p in combinations(range(8, 0, -1), r)
         if all(x - y >= 2 for x, y in zip(p, p[1:]))]

def diagram(p):
    return {(i, j) for i, length in enumerate(p, 1)
            for j in range(i, i + length)}

def mask(p):
    return sum(1 << (x - 1) for x in p)

def endpoint(n, beta):
    triangle = diagram(range(n, 0, -1))
    cells = triangle - {(n + 1 - j, n + 1 - i) for i, j in diagram(beta)}
    lengths = tuple(sum((i, j) in cells for j in range(i, n + 1))
                    for i in range(1, n + 1))
    lam = tuple(x for x in lengths if x)
    assert diagram(lam) == cells
    assert all(x > y for x, y in zip(lam, lam[1:]))
    return lam

def covers(n):
    groups = {}
    for dest in range(1, 1 << n):
        row = 0
        for length in range(n, 0, -1):
            bit = 1 << (length - 1)
            if not dest & bit:
                continue
            row += 1
            if length > 1 and dest & (bit >> 1):
                continue
            src = (dest ^ bit) | (bit >> 1)
            cell = (row, row + length - 1)
            groups.setdefault(cell, ([], []))[0].append(src)
            groups[cell][1].append(dest)
    return [(np.array(groups[cell][0], dtype=np.intp),
             np.array(groups[cell][1], dtype=np.intp))
            for cell in sorted(groups)]

def chains(n, edges, start, ends, D):
    area = n * (n + 1) // 2
    v = np.zeros(1 << n, dtype=object)
    v[mask(start)] = 1
    keys = list(ends)
    indices = [mask(ends[b]) for b in keys]
    counts = {b: [] for b in keys}
    for j in range(1, area - sum(start) + 1):
        w = v.copy()
        for src, dst in edges:
            w[dst] += w[src]
        v = w - v
        for b, value in zip(keys, v[indices]):
            counts[b].append(int(value))
    slopes = {}
    for b in keys:
        d = sum(ends[b]) - sum(start)
        c = counts[b]
        assert c[0] == 1 and c[d - 1] > 0 and not any(c[d:])
        del c[d:]
        scaled = sum((1 if j % 2 else -1) * (D // j) * x
                     for j, x in enumerate(c, 1))
        slopes[b] = Fraction(scaled, D)
    return slopes, counts

records = []
for n in (13, 14, 15):
    area = n * (n + 1) // 2
    D = lcm(*range(1, area + 1))
    edges = covers(n)
    ends = {b: endpoint(n, b) for b in [(), *betas]}
    one, _ = chains(n, edges, (), ends, D)
    uncut = prod(Fraction(i + j - 2, i + j - 1)
                 for i in range(1, n + 1) for j in range(i, n + 1)
                 if (i, j) != (1, 1))
    assert one[()] == uncut
    print("N", n, "uncut slope", uncut)
    dual = {}
    for a in alphas:
        targets = {b: lam for b, lam in ends.items() if b != a}
        assert all(diagram(a) <= diagram(lam) for lam in targets.values())
        two, cs = chains(n, edges, a, targets, D)
        assert two[()] == one[a]
        bs = [b for b in betas if b != a]
        s = min(two[b] for b in bs)
        print(" alpha", a, "tested", len(bs),
              "negative/zero/positive", tuple(sum((two[b] > 0) - (two[b] < 0) == sign
                                                   for b in bs) for sign in (-1, 0, 1)),
              "min", s, "at", [b for b in bs if two[b] == s],
              "strictly below both one-cut slopes",
              sum(two[b] < min(one[a], one[b]) for b in bs))
        for b in bs:
            records.append((two[b], n, a, b, targets[b], one[a], one[b], cs[b]))
            if b in alphas:
                dual[a, b] = cs[b]
    assert dual[alphas] == dual[alphas[::-1]]

best = min(r[0] for r in records)
winners = [r for r in records if r[0] == best]
print("TOTAL", len(records), "GLOBAL MIN", best, "ties", len(winners))
for s, n, a, b, lam, sa, sb, c in winners:
    print("N, alpha, beta, lambda:", n, a, b, lam)
    print("area:", len(c), "alpha-only:", sa, "beta-only:", sb)
    print("Omega(0..3):", (0, c[0], 2*c[0] + c[1], 3*c[0] + 3*c[1] + c[2]))
print("Full C_1,...,C_d for first global minimizer:", winners[0][-1])
```
