```python
from functools import cache
from itertools import product

# Sites start at 0; the thin type is X, Y, Z in that order.
states = list(product(range(3), repeat=2))
edges = {}
for phase, (u, v) in product(range(3), states):
    edges[phase, u, v] = [
        ((x, y, z), ((v + y) % 3, z), x + y + z)
        for x, y, z in product(range(3), repeat=3)
        if (x, y, z)[phase] == 0 and (u + x + y + z) % 3 == 0
    ]

def closed_paths(n, start):
    @cache
    def count(i, state, left):
        if not 0 <= left <= 4 * (n - i):
            return 0
        if i == n:
            return int(state == start and left == 0)
        return sum(count(i + 1, dest, left - d)
                   for _, dest, d in edges[i % 3, *state])

    state, left = start, 3 * n
    total = count(0, state, left)
    path = []
    if total:
        for i in range(n):
            for triple, dest, d in edges[i % 3, *state]:
                if count(i + 1, dest, left - d):
                    path.append(triple)
                    state, left = dest, left - d
                    break
    return total, path

runs = {n: {s: closed_paths(n, s) for s in states} for n in (7, 3, 6, 13)}
for n, row in runs.items():
    print("sites", n, "length", 3*n, "closed multiplicity patterns",
          sum(c for c, _ in row.values()))

def verify(path, q):
    r, h = len(path), q // 3
    t = [tuple(h * a for a in triple) for triple in path]
    assert all(0 <= a <= (1 if j == i % 3 else q - 1)
               for i, triple in enumerate(t) for j, a in enumerate(triple))
    sums = [sum(t[i]) + t[i-1][1] + (1+h)*t[i-2][2] for i in range(r)]
    assert sum(map(sum, t)) == r*q and all(a % q == 0 for a in sums)
    return sums

for period in (3, 6):
    common = [s for s in states if runs[7][s][0] and runs[period][s][0]]
    if common:
        s = common[0]
        base, loop = runs[7][s][1], runs[period][s][1]
        print("common boundary", s, "base", base, "insertable block", loop)
        print("q=9 base integer coordinate sums:", verify(base, 9))
        print("q=9 rank-13 integer coordinate sums:",
              verify(loop * (6 // period) + base, 9))
        break
else:
    for s, (count, path) in runs[7].items():
        if count:
            print("base only", s, path, "q=9 coordinate sums", verify(path, 9))
            break
```
