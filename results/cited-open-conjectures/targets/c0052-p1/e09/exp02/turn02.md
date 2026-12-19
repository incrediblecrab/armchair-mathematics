```python
from functools import cache
from itertools import permutations
from math import comb, factorial, prod

# Close the small-parameter gap, where the common factorial scaling can
# be undefined. Compute the first block independently from Lin–Ma (3.23).
@cache
def plane(ee, oe, odd):
    if min(ee, oe, odd) < 0:
        return 0
    f = factorial
    total = 0
    for oo in range(odd + 1):
        eo = odd - oo
        u, v = oe + oo - eo, ee + eo - oo - 1
        if min(u, v) < 0 or u % 2 or v % 2 or oe + oo == 0:
            continue
        top = ((oe + oo) * f((oe + odd)//2 + ee - 1)
               * f((ee + odd - 1)//2 + oe - 1))
        bot = f(oe)*f(ee)*f(oo)*f(eo)*f(u//2)*f(v//2)
        q, rem = divmod(top, bot)
        assert not rem
        total += q
    return total

@cache
def back(word, b):
    if min(b) < 0:
        return 0
    if not word:
        return plane(*b)
    r = word[-1]
    result = 0
    for x in range(r + 1):
        for y in range(r - x + 1):
            h = (x, y, r-x-y)
            a = tuple(v-r+2*k for v, k in zip(b, h))
            if min(a) < 0:
                continue
            d = [comb(v+k, k) for v, k in zip(b, h)]
            o = [comb(v+k-1, k-1) if k else 0 for v, k in zip(b, h)]
            weight = (prod(d) - sum(d[i]*o[(i+1)%3]*o[(i+2)%3] for i in range(3))
                      - 2*prod(o))
            result += weight * back(word[:-1], a)
    return result

def run(n, w):
    def coeff(j):
        if not 0 <= j <= 4*n+4:
            return 0
        return back(w, (4*n+1, 2*j, 8*n+8-2*j))

    def det(j, rows, cols):
        return sum((-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
                   * prod(coeff(j+x-y) for x, y in zip(rows, p))
                   for p in permutations(cols))

    @cache
    def D(r, j):
        return det(j, range(r), range(r))

    vals = {}
    for r in (3, 4):
        for s in range(r-5, 6-r):
            j = n+s
            v = D(r, j)
            assert v*D(r-2, j) == D(r-1, j)**2 - D(r-1, j-1)*D(r-1, j+1)
            vals[f"D{r}", s] = v
    for s in (-1, 0):
        vals["skew", s] = det(n+s, (0, 1, 4), (0, 2, 3))

    if min(vals.values()) < 0:
        print("candidate", n, w, "negative minors", {k:v for k,v in vals.items() if v<0},
              "full slice", [coeff(j) for j in range(4*n+5)])
    if n == 12:
        print("n=12 independent check, floor(10^18 D4(n)/a_n^4):",
              w, 10**18 * vals["D4", 0] // coeff(n)**4)
    return vals

for w in ((4, 1, 3), (3, 1, 4)):
    counts = [0, 0, 0]
    zeros = []
    for n in range(1, 13):
        vals = run(n, w)
        if n < 12:
            for k, v in vals.items():
                counts[1 + (v > 0) - (v < 0)] += 1
                if not v:
                    zeros.append((n, k))
        back.cache_clear()
        plane.cache_clear()
    print("1..11", w, "(negative, zero, positive)", counts, "zeros", zeros)
```
