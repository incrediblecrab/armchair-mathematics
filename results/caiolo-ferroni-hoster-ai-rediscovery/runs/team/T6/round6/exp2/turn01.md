```python
from functools import cache
from math import comb, factorial
from fractions import Fraction
import sympy as sp

S = [[0] * 15 for _ in range(15)]
S[0][0] = 1
for i in range(1, 15):
    for j in range(1, i + 1):
        S[i][j] = S[i-1][j-1] + j * S[i-1][j]

def flags(n, a, b):
    # b=0: unrestricted free flags. b>0: flag-count difference for one split.
    D = n - 2
    high = 1 << (D-1)

    @cache
    def transitions(i, k, p, rank):
        ans = []
        for q in range(p, 2):
            total = n - rank + q
            for u in range(max(1, total-k), min(i, total-int(b > 0)) + 1):
                v = total-u
                w = S[i][u] * S[k][v]
                if w:
                    ans.append(((u, v, q), w))
        return ans

    # State: block counts on the two sides, and whether the flat contains e.
    hist = [{(a, b, 0): 1}]
    f = [0] * (1 << D)
    for mask in range((1 << D) if b == 0 else high):
        if mask:
            j = mask.bit_length()
            prev = mask ^ (1 << (j-1))
            h = {}
            for state, count in hist[prev].items():
                for target, w in transitions(*state, j):
                    h[target] = h.get(target, 0) + count*w
            hist.append(h)
        if b == 0:
            f[mask] = sum(hist[mask].values())
        else:
            # H+e replaces H and the G+e for three-block G refining H.
            f[mask | high] = sum(c * (p - S[i][2] - S[k][2])
                                 for (i,k,p), c in hist[mask].items())
    return f

def gamma(f, D):
    h = f[:]
    for j in range(D):
        bit = 1 << j
        for m in range(1 << D):
            if m & bit:
                h[m] -= h[m ^ bit]
    g = [0] * (D//2 + 1)
    for m in range(1 << (D-1)):
        if not (m & (m << 1)):
            g[m.bit_count()] += h[((1 << D)-1) ^ m]
    return tuple(g)

def simple_between(lo, hi):
    # Choose a small-denominator rational in the middle half of the gap.
    l, r = (3*lo+hi)/4, (lo+3*hi)/4
    for d in range(1, 100000):
        p = int(l*d) + 1
        if p < r*d:
            return sp.Rational(p, d)
    return (lo+hi)/2

def val(g, z):
    v = 0
    for c in reversed(g):
        v = c - z*v
    return v

z = sp.Symbol("z")
for n in range(7, 14):
    D = n-2
    deg = D//2
    free = gamma(flags(n, n, 0), D)
    assert free[0] == sum(factorial(n-1)//j for j in range(1, n))
    ds = [gamma(flags(n, s+1, n-1-s), D) for s in range(D+1)]
    assert ds == ds[::-1]
    assert all(v[0] == -factorial(s)*factorial(D-s) for s,v in enumerate(ds))
    corners = [free] + [tuple(x+comb(D,s)*y for x,y in zip(free,v))
                        for s,v in enumerate(ds)]
    print("n", n, "free", free, "deltas s=0..floor(D/2)", ds[:deg+1])
    boxes = []
    for s, g in enumerate(corners, -1):
        P = sp.Poly.from_list([(-1)**j*g[j] for j in range(deg,-1,-1)], z)
        intervals = P.intervals(eps=sp.Rational(1, 10**12))
        if not (P.degree() == deg and len(intervals) == deg
                and all(l > 0 and m == 1 for (l,r),m in intervals)):
            print("ROOT EXCEPTION", n, s, g, intervals, flush=True)
            break
        boxes.append([lr for lr,m in intervals])
    else:
        gaps = [(max(b[j][1] for b in boxes), min(b[j+1][0] for b in boxes))
                for j in range(deg-1)]
        if any(l >= r for l,r in gaps):
            print("NO COMMON GAP", n, gaps, flush=True)
            continue
        sep = [simple_between(l,r) for l,r in gaps]
        ratios = []
        for j,c in enumerate([sp.Integer(0)] + sep):
            values = [(-1)**j * val(g,c) for g in corners]
            assert min(values) > 0
            ratios.extend(Fraction(v, values[0]) for v in values)
        assert all(g[-1] > 0 for g in corners)
        ratios.extend(Fraction(g[-1], free[-1]) for g in corners)
        print("CERT magnitudes", tuple(map(str,sep)),
              "min signed corner/free ratio incl 0, leading", min(ratios),
              "max", max(ratios), "corners", len(corners), flush=True)
```
