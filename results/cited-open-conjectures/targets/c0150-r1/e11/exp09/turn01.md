```python
from functools import cache
from itertools import combinations

p = 998244353
q = pow(2, -1, p)  # Exact reduction of the rational evaluation q=1/2.
moment = [None] + [pow((1 - pow(q, j, p)) % p, -1, p) for j in range(1, 216)]

def node(*children):
    return tuple(sorted(children))

@cache
def order(t):
    return 1 + sum(map(order, t))

@cache
def allowed(t):
    # Coefficients in z of S_t - B_t(z), in increasing order.
    prod = [1]
    for child in t:
        a = allowed(child)
        nxt = [0] * (len(prod) + len(a) - 1)
        for i, x in enumerate(prod):
            for j, y in enumerate(a):
                nxt[i+j] += x*y
        prod = [x % p for x in nxt]
    s = sum(x * moment[i] for i, x in enumerate(prod, 1)) % p
    ans = (s,) + tuple(-x % p for x in prod)
    assert len(ans) == order(t) + 1 and ans[-1] == (-1)**order(t) % p
    return ans

def quarter(bits, a, b):
    level = [a if bit == "1" else b for bit in bits]
    while len(level) > 1:
        level = [node(x, y) for x, y in zip(level[::2], level[1::2])]
    return level[0]

masks = [(4, "1100", "1010"), (5, "11000000", "10001000")]

def graft(a, b):
    # Join roots by an edge, retaining the root of a.
    return node(*a, b)

def lift(a, b):
    # New root o in A-A-o-B-B versus A-B-o-A-B.
    return node(graft(a, a), graft(b, b)), node(graft(b, a), graft(a, b))

def all_small():
    catalog = {1: [()]}
    for n in range(2, 7):
        pool = [(s, t) for s in range(1, n) for t in catalog[s]]
        def children(left, first):
            if not left:
                yield ()
            for j in range(first, len(pool)):
                s, t = pool[j]
                if s > left:
                    break
                for rest in children(left-s, j):
                    yield (t,) + rest
        catalog[n] = sorted({node(*c) for c in children(n-1, 0)})
    return catalog

def test(label, pairs):
    # Test both interpretations: replace the binary leaf by the gadget root
    # (stem=0), or attach it by an edge to the retained leaf (stem=1).
    for stem in (0, 1):
        for depth, x, y in masks:
            count = ties = 0
            delta = 1
            for a0, b0 in pairs:
                for a, b in ((a0, b0), (b0, a0)):
                    if stem:
                        a, b = node(a), node(b)
                    u, v = quarter(x, a, b), quarter(y, a, b)
                    f, g = allowed(u), allowed(v)
                    assert order(u) == order(v) and f[-1] == g[-1]
                    d = (f[0] - g[0]) % p
                    ties += (d == 0)
                    delta = delta*d*d % p
                    count += 1
            print(label, "stem", stem, "depth", depth, "ordered", count,
                  "constant-term ties", ties, "product of squared differences", delta)

cat = all_small()
print("rooted catalog sizes:", [len(cat[n]) for n in cat])
assert [len(cat[n]) for n in cat] == [1, 1, 2, 4, 9, 20]
test("all equal-order tips through 6",
     [pair for ts in cat.values() for pair in combinations(ts, 2)])
test("25-vertex lifts of all order-6 pairs",
     [lift(a, b) for a, b in combinations(cat[6], 2)])

center, end = node((), ()), node(node(()))
a6, b6 = graft(center, end), graft(end, center)
for a, b in ((center, end), (a6, b6), lift(a6, b6)):
    for depth, x, y in masks:
        stem = int(depth == 4)
        aa, bb = (node(a), node(b)) if stem else (a, b)
        u, v = quarter(x, aa, bb), quarter(y, aa, bb)
        print("explicit P3-based example: tip order", order(a), "stem", stem,
              "depth", depth, "quarter order", order(u), "host order", 4*order(u)+3,
              "[z^0] allowed X,Y at q=1/2 mod p:", allowed(u)[0], allowed(v)[0])
```
