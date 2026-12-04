```python
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

n, p, q = 48, 6, 8
ranks = range(p, n - q + 1)
lengths = range(6, 41, 2)

def katona_count(d, t):
    e = d - (d - t) % 2
    return (1 << (d - e)) * sum(comb(e, i) for i in range((e + t) // 2, e + 1))

products = {}
for d in ranks:
    A, B = katona_count(d, p), katona_count(n - d, q)
    products[d] = (A * B, A, B)
P = max(x[0] for x in products.values())
print("P, maximizing (block sizes, factor counts):", P,
      [(d, n-d, A, B) for d, (v, A, B) in products.items() if v == P])

T = [[max(p, k + l - n + q) for l in range(n + 1)] for k in range(n + 1)]

def self_h(k, m):
    return (m + T[k][k] + 1) // 2

@cache
def size(k, m, h):
    return sum(comb(m, i) * comb(n - m, k - i)
               for i in range(max(h, k - (n - m)), min(m, k) + 1))

def margin(x, y):
    k, m, h = x
    l, d, j = y
    return h + j - max(m, d) - T[k][l]

def compatible(rows):
    return all(margin(x, y) >= 0 for x, y in combinations_with_replacement(rows, 2))

def outer_rows(ks, m):
    return [(k, m, self_h(k, m)) for k in ks if self_h(k, m) <= min(k, m)]

best = {}
def record(key, value, params, rows):
    if key not in best or value > best[key][0]:
        best[key] = [value, 1, params, tuple(sorted(rows))]
    elif value == best[key][0]:
        best[key][1] += 1

for r in range(1, 7):
    low = {m: outer_rows(range(p, 24-r), m) for m in lengths}
    high = {m: outer_rows(range(23+r, n-q+1), m) for m in lengths}
    valid = ties = wins = 0
    for a, c in product(lengths, repeat=2):
        outer = low[a] + high[c]
        if not compatible(outer):
            continue
        outer_size = sum(size(*row) for row in outer)
        for b in lengths:
            middle = []
            for k in range(24-r, 23+r):
                h = max([self_h(k, b)] +
                        [T[k][l] + max(b, d) - j for l, d, j in outer])
                if h <= min(k, b):
                    middle.append((k, b, h))
            if not compatible(middle):
                continue
            assert all(margin(x, y) >= 0 for x in middle for y in outer)
            rows = outer + middle
            v = outer_size + sum(size(*row) for row in middle)
            valid += 1
            ties += v == P
            wins += v > P
            params = (r, a, b, c)
            for tag in ("all", "moving"):
                if tag == "moving" and len({m for k, m, h in rows}) < 2:
                    continue
                record((r, tag), v, params, rows)
                record((0, tag), v, params, rows)
    print("r, tried, valid, ties with P, above P:", r, len(lengths)**3, valid, ties, wins)
    for tag in ("all", "moving"):
        if (r, tag) in best:
            v, count, params, _ = best[r, tag]
            print(" ", tag, "max, excess, multiplicity, example:", v, v-P, count, params)

for tag in ("all", "moving"):
    v, count, params, rows = best[0, tag]
    margins = [(margin(x, y), x[0], y[0]) for x, y in combinations_with_replacement(rows, 2)]
    assert sum(size(*row) for row in rows) == v and min(margins)[0] >= 0
    print("CERTIFICATE:", tag, "(r,low,middle,high) =", params,
          "size =", v, "excess =", v-P, "number of maximizing tuples =", count)
    print("minimum (margin,k,l) =", min(margins), "pairs checked =", len(margins))
    print("nonempty (k,m,h):", rows)
```
