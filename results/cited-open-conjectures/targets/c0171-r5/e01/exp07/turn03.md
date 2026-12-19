```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt

# Resolve possible ties in the two reported extrema using exact radical coefficients.
D = 6 * 10**30

@cache
def bounds(q):
    z = isqrt(D*D // q)
    return z, z + (z*z*q != D*D)

@cache
def basis(q):
    v = next(i for i in range(isqrt(q), 0, -1) if q % (i*i) == 0)
    b = q // (v*v)
    return b, Fraction(1, v*b)

def radical(Q, k, r):
    terms = Counter({1: Fraction(-r)})
    for q, n in Q.items():
        b, coeff = basis(q)
        terms[b] += k*n*coeff
    return {b: a for b, a in terms.items() if a}

gap = {1: Fraction(-7, 6), 6: Fraction(2, 3)}
gain = {1: Fraction(-1, 2), 2: Fraction(1)}
gap_hi = 4*bounds(6)[1] - 7*D//6
gain_hi = 4*bounds(8)[1] - D//2

def jumps(w, s, sign):
    p = len(w)
    result = []
    for i in range(p):
        j, cost = i + sign, 1
        while cost + w[j % p] <= s:
            cost += w[j % p]
            j += sign
        result.append(j-i)
    return result

gap_ties = gain_ties = chorded = 0
gap_example = gain_example = None
for s in range(2, 13):
    words = {(s,)*a + (1,)*b + (u,)*c
             for a in range(1, 9) for b in range(9)
             for c in range(9) for u in range(1, s+1)}
    for w in words:
        p = len(w)
        f, g = jumps(w, s, 1), jumps(w, s, -1)
        if max(f) == 1:
            continue
        chorded += 1
        d = [z-y for z, y in zip(f, g)]
        Q = Counter(d[i]*d[(i+j) % p] for i in range(p) for j in range(1, f[i]+1))
        lo = sum(n*bounds(q)[0] for q, n in Q.items())
        v = h = 0
        while v < p:
            v += f[v % p]
            h += 1
        assert v == p
        if 2*lo - h*D <= gain_hi:
            assert radical(Q, 2, h) == gain
            gain_ties += 1
            item = (p, s, w, h, sorted(Q.items()))
            if gain_example is None or item < gain_example:
                gain_example = item

        kmin = max(10, 2*s)//p + 1
        last = max(5, kmin) + 1
        x = y = list(range(p))
        k, t, span = kmin, 0, 1
        while k <= last:
            old_span = span
            x, y = [z+f[z % p] for z in x], [z+g[z % p] for z in y]
            span = max(a-b+1 for a, b in zip(x, y))
            t += 1
            while k <= last and span >= k*p:
                assert old_span < k*p
                if k*lo - t*D <= gap_hi:
                    assert radical(Q, k, t) == gap
                    gap_ties += 1
                    item = (k*p, s, w, k, t, sorted(Q.items()), old_span, span)
                    if gap_example is None or item < gap_example:
                        gap_example = item
                k += 1

assert gap_ties and gain_ties
print("Chorded words:", chorded)
print("Exact minimum R-rad = (2/3)*sqrt(6)-7/6; tied (s,w,k):", gap_ties)
print("Least-order attaining (M,s,w,k,rad,Q,previous span,final span):", gap_example)
print("Exact minimum two-period gain = sqrt(2)-1/2; tied (s,w):", gain_ties)
print("Shortest attaining (p,s,w,h,Q):", gain_example)
```
