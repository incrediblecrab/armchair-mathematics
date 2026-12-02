```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import prod
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

def flag_gamma(d, rank, delete_point):
    R, *z = ring(",".join(f"z{i}" for i in range(len(d))), ZZ)
    q = [2 + x for x in z]
    top = (1, *d)
    point = (1, *(0 for _ in d))
    interior = [
        t for t in product(range(2), *(range(n + 1) for n in d))
        if 0 < sum(t) < rank and not (delete_point and t == point)
    ]

    @cache
    def gaussian(i, n, k):
        if k == 0 or k == n:
            return R.one
        return gaussian(i, n-1, k-1) + q[i]**k * gaussian(i, n-1, k)

    @cache
    def down(t, s):
        c, *u = t
        b, *v = s
        return prod((gaussian(i, n, k) * q[i]**((c-b)*k)
                     for i, (n, k) in enumerate(zip(u, v))), start=R.one)

    @cache
    def alpha(t, mask):
        if not mask:
            return R.one
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        return sum((down(t, s) * alpha(s, rest) for s in interior
                    if sum(s) == j and all(a <= b for a, b in zip(s, t))),
                   R.zero)

    full = (1 << (rank-1)) - 1
    beta = [alpha(top, m) for m in range(full + 1)]
    for i in range(rank-1):
        for m in range(full + 1):
            if m & (1 << i):
                beta[m] = beta[m] - beta[m ^ (1 << i)]
    g = [R.zero for _ in range((rank-1)//2 + 1)]
    for s in range(1 << (rank-2)):
        if not s & (s << 1):
            g[s.bit_count()] += beta[full ^ s]
    return g

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def evaluate(p, q):
    return sum(int(c) * prod((x-2)**k for x, k in zip(q, e))
               for e, c in p.items())

for name, dims, r, delete in [
    ("parallel (3,4)", (2,3), 6, False),
    ("truncated (4,4)", (3,3), 6, False),
    ("deleted (3,3,3)", (2,2,2), 7, True),
]:
    g = flag_gamma(dims, r, delete)
    D = disc(g)
    n = len(dims)
    print("\n" + name, flush=True)
    print("gamma at all q=2:", [evaluate(p, (2,)*n) for p in g])
    print("discriminant in z_i=q_i-2:",
          "degrees", tuple(max(e[i] for e in D) for i in range(n)),
          "nonzero coefficients", len(D),
          "negative coefficients", sum(c < 0 for c in D.values()),
          "least nonzero coefficient", min(D.values()),
          "constant", D.get((0,)*n, 0), flush=True)

    if name.startswith("parallel"):
        orders = (2,3,4,5,7,8,9,11,13,16,25,27,64,101,256,1024,2**32)
        grid = product(orders, repeat=n)
    else:
        grid = combinations_with_replacement(
            tuple(2**k for k in (1,2,3,4,5,6,8,12,16,24,32,64)), n)
    best = None
    tested = 0
    for qs in grid:
        v = tuple(evaluate(p, qs) for p in g)
        delta = disc(v)
        assert min(v) > 0
        tested += 1
        if delta < 0:
            print("COUNTEREXAMPLE:", qs, "gamma", v, "discriminant", delta,
                  flush=True)
            break
        scale = v[1]**2 if len(v) == 3 else (v[1]*v[2])**2
        ratio = Fraction(delta, scale)
        if best is None or ratio < best[0]:
            best = (ratio, qs)
    else:
        print("grid:", tested, "nonnegative discriminants; minimum normalized",
              best[0], "at", best[1], flush=True)
```
