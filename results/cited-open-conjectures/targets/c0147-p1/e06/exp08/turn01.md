```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, permutations
from math import factorial, prod
from time import monotonic
import gc

def experiment(mu, lam, k, control=False):
    start = monotonic()
    n, L = sum(mu), len(lam)
    assert sum(lam) == n and len(mu) <= L

    @cache
    def pref(y):
        return tuple(accumulate(y))

    def dominates(y, w):
        return len(y) <= len(w) and all(a >= b for a, b in zip(pref(y), pref(w)))

    upper = pref(mu + (0,) * (L - len(mu)))
    lower = pref(lam)
    interval = []
    def build(i, s, last, parts):
        if i == L:
            if s == n:
                interval.append(tuple(x for x in parts if x))
            return
        for a in range(min(last, upper[i] - s), max(0, lower[i] - s) - 1, -1):
            build(i + 1, s + a, a, parts + (a,))
    build(0, 0, mu[0], ())
    assert interval[0] == mu and interval[-1] == lam
    cuts = Counter(sum(v[:3]) for v in interval)
    assert set(cuts) == set(range(lower[2], upper[2] + 1))
    print("case", mu, lam, k, "interval", len(interval), "first-three totals", dict(sorted(cuts.items())), flush=True)

    @cache
    def heights(y):
        return tuple(sum(a >= j for a in y) for j in range(1, y[0] + 1)) if y else ()

    cell = [a-j + k*(heights(mu)[j-1]-i)
            for i, a in enumerate(mu) for j in range(1, a+1)]
    D = sum(e-1 for e in cell)
    h = D // 2

    # Exact balanced-radix encoding through q^h. HHL monomial positivity
    # bounds every normalized monomial digit by J_norm(1^L) at q=1.
    # Principal specialization gives the product below. The alternant has L! terms.
    bound = factorial(L) * prod(j + k*(L-i) for i,a in enumerate(mu) for j in range(a))
    width = bound.bit_length() + 2
    B = 1 << width
    bits = width * (h+1)
    mask = (1 << bits) - 1

    def factors(count):
        return (tuple(e for e,m in count.items() for _ in range(m)),
                tuple(e for e,m in count.items() for _ in range(-m)))

    def scale(x, f):
        x &= mask
        for e in f[0]:
            if e <= h:
                x = (x - (x << (width*e))) & mask
        for e in f[1]:
            shift = width*e
            while shift < bits:
                x = (x + (x << shift)) & mask
                shift *= 2
        return x

    @cache
    def strip(y, z):
        # Bhattacharya (22): changed rows and unchanged columns.
        f = Counter()
        hy, hz = heights(y), heights(z)
        for i, a in enumerate(z):
            if a == y[i]:
                continue
            for j in range(1, a+1):
                if hy[j-1] == hz[j-1]:
                    kl = k*(hz[j-1]-1-i)
                    u, v = a-j+kl, y[i]-j+kl
                    f[u+k] += 1
                    f[v+1] += 1
                    f[u+1] -= 1
                    f[v+k] -= 1
        fs = factors(f)
        return fs, Fraction(prod(fs[0]), prod(fs[1]))

    @cache
    def preds(y, r, length):
        ans = []
        def rec(i, rem, z):
            if i == len(y):
                if rem == 0:
                    ans.append(tuple(a for a in z if a))
                return
            nxt = y[i+1] if i+1 < len(y) else 0
            lo = max(0, rem-nxt, y[i] if i >= length else 0)
            for take in range(lo, min(rem, y[i]-nxt)+1):
                rec(i+1, rem-take, z+(y[i]-take,))
        rec(0, r, ())
        return ans

    @cache
    def kostka(y, w):
        if y == w:
            return 1
        if not dominates(y, w):
            return 0
        return sum(kostka(z, w[:-1]) for z in preds(y, w[-1], len(w)-1))

    @cache
    def weighted(y, w):
        if y == w:
            return 1, 1
        total, jack = 0, 0
        for z in preds(y, w[-1], len(w)-1):
            if dominates(z, w[:-1]):
                a, b = weighted(z, w[:-1])
                f, f1 = strip(y, z)
                total += scale(a, f)
                jack += f1*b
        return total & mask, jack

    mon = {v: weighted(mu, v) for v in interval}
    sch = []
    for i, v in enumerate(interval):
        a = mon[v][0]
        for j in range(i):
            u = interval[j]
            if dominates(u, v):
                a -= kostka(u, v)*sch[j]
        sch.append(a & mask)

    # Independent check of the triangular solve by the Schur alternant.
    col = Counter()
    for p in permutations(range(L)):
        w = [a+j-i for i,(a,j) in enumerate(zip(lam,p))]
        if min(w) < 0:
            continue
        v = tuple(sorted(filter(None,w), reverse=True))
        if v in mon:
            inv = sum(j > b for i,j in enumerate(p) for b in p[i+1:])
            col[v] += (-1)**inv
    pos = sum(c*mon[v][0] for v,c in col.items() if c > 0)
    neg = sum(-c*mon[v][0] for v,c in col.items() if c < 0)
    assert (pos-neg) & mask == sch[-1]

    norm = Counter(cell)
    norm[1] -= n
    nf = factors(norm)
    def digits(x):
        x = scale(x, nf)
        out = []
        for _ in range(h+1):
            a = x & (B-1)
            if a >= B//2:
                a -= B
            out.append(a)
            x = (x-a) >> width
        return out
    low = digits(sch[-1])
    full = low + (low[::-1] if D % 2 else low[-2::-1])
    jack = prod(cell)*sum(c*mon[v][1] for v,c in col.items() if c)
    assert sum(full) == jack, ("independent q=1 check failed", sum(full), jack)
    supp = [d for d,a in enumerate(full) if a]
    bad = [(d,a) for d,a in enumerate(full) if a < 0]
    print("D", D, "support endpoints", (supp[0],supp[-1]) if supp else None,
          "nonzero", len(supp), "negative count", len(bad), "first negative", bad[:1],
          "nondecreasing to midpoint", all(a<=b for a,b in zip(low,low[1:])), flush=True)
    if supp:
        d = supp[0]
        print("first degree", d, "first coefficients", full[d:d+7],
              "leading signed totals", (digits(pos)[d],digits(neg)[d]),
              "midpoint", low[-1], "N(1)", int(jack), flush=True)
    if control:
        assert low[:6] == [0,0,0,0,0,1], low[:6]
    print("elapsed", round(monotonic()-start,2), flush=True)
    for f in (weighted, kostka, preds, strip, heights, pref):
        f.cache_clear()

seed = (15,12,9,4,4,3,1,1)
for mu,lam,k,ctrl in [
    ((16,14,6,6,4,2,1), seed, 2, True),
    ((16,14,7,5,4,2,1), seed, 2, False),
    ((16,14,7,5,3), (15,12,9,3,3,3), 3, False),
    ((16,13,11,9,8), (13,13,13,9,6,3), 3, False),
]:
    experiment(mu,lam,k,ctrl)
    gc.collect()
```
