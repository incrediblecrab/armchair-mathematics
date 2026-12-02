```python
from functools import cache
from itertools import product
from math import comb

leaf = ()

def host(parity, tip):
    arms = []
    for w in product((0, 1), repeat=4):
        if sum(w) % 2 == parity:
            t = tip
            for bit in reversed(w):
                t = (leaf, t) if bit == 0 else ((t,),)
            arms.append(t)
    return tuple(arms)

@cache
def order(t):
    return 1 + sum(map(order, t))

tests = []
for name, tip in [("paired", (leaf,)), ("binary3", (leaf, leaf)),
                  ("binary7", ((leaf, leaf), (leaf, leaf)))]:
    e, o = (host(i, tip) for i in (0, 1))
    tests.extend([(name, e, o), (name + "+hub-leaf", e + (leaf,), o + (leaf,))])

e, o = (host(i, leaf) for i in (0, 1))
tests.append(("singleton", e, o))
for r in range(1, 5):
    tests.append((f"bouquet{r}", e + (o,) + (leaf,)*r, o + (e,) + (leaf,)*r))

path3, fork3 = ((leaf,),), (leaf, leaf)
tests.append(("marked:path/fork", host(0, path3) + host(1, fork3),
              host(0, fork3) + host(1, path3)))

# Independent integer certificate directly from proper colorings:
# a coloring of weight <= K uses only colors 0,...,K.
for K in (96, 128, 160):
    if not tests:
        break
    N = max(order(e) for _, e, o in tests)
    # Pack the coefficient of q^j into digit j. Even without any edge
    # restrictions there are at most binom(N+K-1,K) assignments of weight j<=K.
    width = comb(N+K-1, K).bit_length() + 1
    mask = (1 << (width*(K+1))) - 1
    digit = (1 << width) - 1

    @cache
    def series(t):
        children = [series(u) for u in t]
        by_color = []
        for c in range(K+1):
            v = 1 << (width*c)
            for total, conditional in children:
                v = (v * (total - conditional[c])) & mask
                if not v:
                    break
            by_color.append(v)
        return sum(by_color), tuple(by_color)

    def first(x):
        return ((x & -x).bit_length()-1) // width

    def coeff(x, j):
        return (x >> (j*width)) & digit

    pending = []
    for name, e, o in tests:
        n = order(e)
        assert n == order(o)
        a, b = series(e)[0], series(o)[0]
        if a == b:
            pending.append((name, e, o))
            continue
        j = first(a ^ b)
        print(name, "n", n, "minimum weights", first(a), first(b),
              "first differing weight", j, "integer counts", coeff(a, j), coeff(b, j))
    series.cache_clear()
    tests = pending
if tests:
    print("No coefficient difference through degree", K, "for", [x[0] for x in tests])
```
