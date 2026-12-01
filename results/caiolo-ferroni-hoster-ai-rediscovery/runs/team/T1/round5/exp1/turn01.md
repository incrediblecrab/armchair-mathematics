```python
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod

n = (3, 4, 6, 9)
pairs = tuple(combinations(range(4), 2))
full = (2, 2, 2, 2)
states = tuple(product(range(3), repeat=4))

@cache
def flags(upper, mask):
    if not mask:
        return 1
    r = mask.bit_length()
    rest = mask ^ (1 << (r - 1))
    return sum(
        prod(n[i] for i in range(4) if upper[i] == 2 and v[i] == 1)
        * flags(v, rest)
        for v in states
        if sum(v) == r and all(a <= b for a, b in zip(v, upper))
    )

def gamma(f):
    h = list(f)
    for i in range(5):
        bit = 1 << i
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if not (s & (s << 1)) and s.bit_count() == k)
                 for k in range(3))

base = gamma([flags(full, s) for s in range(32)])
print("G_empty, ascending:", base)
deltas = []
for i, j in pairs:
    u = tuple(1 if k in (i, j) else 2 for k in range(4))
    f = [flags(u, s) for s in range(32)]
    df = [f[s ^ 16] - f[s] if s & 16 else 0 for s in range(32)]
    assert f[16] == 2 + sum(n[k] for k in range(4) if k not in (i, j))
    d = gamma(df)
    assert d == tuple(-v for v in gamma(f))
    deltas.append(d)
    print("type", (i + 1, j + 1), "delta", d, "single G",
          tuple(a + b for a, b in zip(base, d)))

def gap(g):
    a, b, c = g
    return Fraction(b*b - 4*a*c, b*b)

rows = {}
for m in product(*(range(1 + min(n[i], n[j])) for i, j in pairs)):
    if any(sum(t for t, edge in zip(m, pairs) if i in edge) > n[i]
           for i in range(4)):
        continue
    g = tuple(base[k] + sum(t*d[k] for t, d in zip(m, deltas))
              for k in range(3))
    assert min(g) > 0
    rows[m] = (g, gap(g))

print("feasible vectors:", len(rows), "distinct G:", len({g for g, _ in rows.values()}))
print("coefficient minima:", tuple(min(g[k] for g, _ in rows.values()) for k in range(3)))
for name, extreme in (("minimum", min), ("maximum", max)):
    value = extreme(q for g, q in rows.values())
    winners = [m for m, (g, q) in rows.items() if q == value]
    print(name, "normalized discriminant:", value, "multiplicities:", winners)
    for m in winners[:1]:
        (a, b, c), _ = rows[m]
        h = (a, 5*a+b, 10*a+3*b+c)
        print("G:", (a,b,c), "integer discriminant:", b*b-4*a*c,
              "H* ascending:", h + h[::-1])

print("max 16 G(-1/4):", max(16*a-4*b+c for (a,b,c), _ in rows.values()))
for k, (i,j) in enumerate(pairs):
    signs = {-1: 0, 0: 0, 1: 0}
    for m, (_, q) in rows.items():
        v = m[:k] + (m[k]+1,) + m[k+1:]
        if v in rows:
            q1 = rows[v][1]
            signs[(q1 > q) - (q1 < q)] += 1
    print("add type", (i+1,j+1), "gap decreases/equal/increases:",
          (signs[-1], signs[0], signs[1]))
```
