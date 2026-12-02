```python
from functools import cache
from collections import defaultdict

def node(*children):
    return tuple(sorted(children))

def attach(inner, outer):
    return node(*inner, outer)

leaf = node()
middle = node(leaf, leaf)
end = node(node(leaf))
A, B = attach(middle, end), attach(end, middle)

def lift(a, b):
    return (node(attach(a, a), attach(b, b)),
            node(attach(b, a), attach(a, b)))

pairs = [(A, B)]
for _ in range(2):
    pairs.append(lift(*pairs[-1]))

@cache
def order(t):
    return 1 + sum(map(order, t))

for (a, b), n in zip(pairs, (6, 25, 101)):
    assert order(a) == order(b) == n and a != b
    if n > 6:
        assert [order(u) for u in a] == [order(u) for u in b] == [n // 2] * 2

p = 998244353
for q in (3, 243):
    h = [0] + [pow(1 - pow(q, j, p), -1, p) for j in range(1, 102)]

    @cache
    def rooted(t):
        f = [0, 1]
        for u in t:
            g, s = rooted(u)
            factor = [s] + [-x for x in g[1:]]
            out = [0] * (len(f) + len(g) - 1)
            for i, x in enumerate(f):
                for j, y in enumerate(factor):
                    out[i+j] += x*y
            f = [x % p for x in out]
        return f, sum(x*h[j] for j, x in enumerate(f)) % p

    for a, b in pairs:
        print("full: n, q, S_A, S_B =", order(a), q, rooted(a)[1], rooted(b)[1])

    if q != 3:
        continue

    # (k,j): k arbitrary cut edges, root component size j.
    # Each nonroot component of size d already contributes h[d].
    @cache
    def cuts(t):
        f = {(0, 1): 1}
        for u in t:
            g = cuts(u)
            factor = defaultdict(int, g)
            for (k, j), x in g.items():
                factor[k+1, 0] += x*h[j]
            out = defaultdict(int)
            for (k, i), x in f.items():
                for (l, j), y in factor.items():
                    out[k+l, i+j] += x*y
            f = {key: x % p for key, x in out.items() if x % p}
        return f

    def close(t):
        vals = [0] * order(t)
        for (k, j), x in cuts(t).items():
            vals[k] += x*h[j]
        vals = [v % p for v in vals]
        assert sum((-1)**(order(t)-1-k) * v for k, v in enumerate(vals)) % p == rooted(t)[1]
        return vals

    for a, b in pairs:
        x, y = cuts(a), cuts(b)
        key = next((key for key in sorted(x.keys() | y.keys())
                    if x.get(key, 0) != y.get(key, 0)), None)
        v, w = close(a), close(b)
        k = next((i for i in range(len(v)) if v[i] != w[i]), None)
        print("n =", order(a), "first rooted cut witness (k,j; values):",
              (key, x.get(key, 0), y.get(key, 0)) if key else None,
              "first unrooted cut witness (k; values):",
              (k, v[k], w[k]) if k is not None else None)

# Directly count colorings by chromatic sum, independently of inclusion-exclusion.
# No color > D can contribute through q^D. Pack coefficients as base-2^bits digits;
# each retained count is <= binom(101+D,D) < 2^bits, so no digit carries.
D = 100
bits = 101 + D + 1
digit = (1 << bits) - 1
mask = (1 << (bits * (D + 1))) - 1

@cache
def series(t):
    children = [series(u) for u in t]
    by_color = []
    for c in range(D + 1):
        v = 1 << (bits*c)
        for colors, total in children:
            v = (v * (total - colors[c])) & mask
        by_color.append(v)
    return by_color, sum(by_color)

for a, b in pairs[1:]:
    x, y = series(a)[1], series(b)[1]
    for d in range(D + 1):
        u, v = (x >> (bits*d)) & digit, (y >> (bits*d)) & digit
        if u != v:
            print("first unequal integer coefficient: n, degree, A, B =", order(a), d, u, v)
            break
    else:
        print("n =", order(a), "equal integer coefficients through", D)
```
