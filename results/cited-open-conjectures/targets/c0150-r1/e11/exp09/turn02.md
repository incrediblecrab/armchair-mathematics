```python
from functools import cache

def node(*children):
    return tuple(sorted(children))

@cache
def order(t):
    return 1 + sum(map(order, t))

def graft(a, b):
    return node(*a, b)

def lift(a, b):
    return node(graft(a, a), graft(b, b)), node(graft(b, a), graft(a, b))

def quarter(mask, a, b):
    level = [a if bit == "1" else b for bit in mask]
    while len(level) > 1:
        level = [node(x, y) for x, y in zip(level[::2], level[1::2])]
    return level[0]

def coefficients(x, y, W):
    N = order(x)
    assert N == order(y)
    # A coefficient of weight w <= W counts at most binom(N+w-1,w)
    # assignments, so this radix prevents carries in every retained digit.
    stride = N + W + 1
    digit = (1 << stride) - 1
    mask = (1 << (stride * (W + 1))) - 1

    @cache
    def fixed(t):
        children = [fixed(u) for u in t]
        by_color = []
        for c in range(W + 1):
            v = 1
            for total, counts in children:
                v = (v * (total - counts[c])) & mask
            by_color.append((v << (stride * c)) & mask)
        return sum(by_color), by_color

    def first_diff(f, g):
        d = f ^ g
        if not d:
            return None
        w = ((d & -d).bit_length() - 1) // stride
        return w, (f >> (stride*w)) & digit, (g >> (stride*w)) & digit

    fx, fy = fixed(x)[0], fixed(y)[0]
    occupied = ((fx & -fx).bit_length()-1)//stride if fx else None
    diff = first_diff(fx, fy)
    fixed.cache_clear()
    return occupied, diff

center, end = node((), ()), node(node(()))
a6, b6 = graft(center, end), graft(end, center)
for a, b in ((center, end), (a6, b6), lift(a6, b6)):
    for depth, xm, ym in ((4, "1100", "1010"), (5, "11000000", "10001000")):
        for stem in (0, 1):
            aa, bb = (node(a), node(b)) if stem else (a, b)
            x, y = quarter(xm, aa, bb), quarter(ym, aa, bb)
            n = order(x)
            for W in (n//2 + 20, n + 24, 2*n + 32):
                occupied, diff = coefficients(x, y, W)
                if diff is not None:
                    break
            assert diff is not None
            print("tip", order(a), "depth", depth, "stem", stem,
                  "quarter", n, "host", 4*n+3, "min weight X", occupied,
                  "first [q^w z^0] difference (w,X,Y):", diff, flush=True)
```
