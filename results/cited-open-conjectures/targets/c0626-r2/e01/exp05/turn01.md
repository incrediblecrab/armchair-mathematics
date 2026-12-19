```python
from collections import defaultdict
from itertools import product
from math import comb, prod

def trace_counts(p, r, c, h, j):
    choose = [comb(p - 1, t) for t in range(p)]
    edges = {}
    for d, u in product((1, 2), range(p)):
        row = []
        for v in range(p):
            x = (-c * (v + d*u) - h - c*(1+d)*j) % p
            row.append((v, x + v, choose[x] * choose[v]))
        edges[d, u] = row
    counts = defaultdict(int)
    for start in range(p):
        dp = {(start, h+j): 1}
        for d in [2] + [1]*(r-1):
            nxt = defaultdict(int)
            for (u, length), count in dp.items():
                for v, delta, weight in edges[d, u]:
                    nxt[v, length + delta] += count * weight
            dp = nxt
        for (end, length), count in dp.items():
            if end == start:
                counts[length] += count
    return counts

def witness(p, r, c):
    # Start with the entire standard atom, retaining its marker.
    a = pow(c, -1, p)
    v = [0]*(r-2) + [a, p-a]
    x = [p-1]*r
    x[r-2] -= 1
    x[0] -= p-2
    assert all(0 <= t < p for t in x + v)
    assert 1 + sum(x) + sum(v) == r*(p-1) + 2
    coords = [(1 + x[i] + c*v[i] + (2 if i == 0 else 1)*c*v[i-1]) % p
              for i in range(r)]
    assert coords == [0]*r
    return v[-2:], prod(comb(p-1, t) for t in x + v)

p, r = 5, 7
D = r*(p-1) + 1
flags = list(product((0, 1), repeat=2))
print("D =", D, "length =", 2*D, "target =", D+1, "flag order =", flags)
for c in range(1, p):
    F = {flag: trace_counts(p, r, c, *flag) for flag in flags}
    for h, j in flags:
        assert all(F[h, j][t] == F[1-h, 1-j][2*D-t] for t in range(2*D+1))
    parts = [F[flag][D+1] for flag in flags]
    tail, weight = witness(p, r, c)
    assert parts[flags.index((1, 0))] >= weight
    print("c =", c, "flag counts =", parts, "N30 =", sum(parts),
          "witness twisted tail =", tail, "indexed weight =", weight)
```
