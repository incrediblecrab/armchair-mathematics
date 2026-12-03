```python
from math import comb, factorial, isqrt
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left

def central_n(h):
    # Rational bounds for log(3) = sum_{r>=0} 4^(-r)/(2r+1).
    p = h + 24
    log_lo = sum(Fraction(1, (2*r + 1) * 4**r) for r in range(p))
    log_hi = log_lo + Fraction(4, 3 * (2*p + 1) * 4**p)
    D = 2**(h + 36)
    t = isqrt(2 * D*D)
    lo = 2**h * (3 + 2*Fraction(t, D)) / log_hi
    hi = 2**h * (3 + 2*Fraction(t+1, D)) / log_lo
    assert int(lo) == int(hi)
    return int(lo)

def entry(n, k):
    assert 1 <= k <= n and n < 2*k + 2
    term = comb(n, k)**2 * factorial(n-k)
    total = term
    for l in range(k, n):
        num = term * (2*l) * (2*l+1) * (n-l)
        den = (l+1-k) * (l+k) * (l+1)**2
        term, rem = divmod(num, den)
        assert not rem
        total += -term if (l-k) % 2 == 0 else term
    return total

# Independent check of the signed sum against the permutation definition.
counts = [0]*9
for perm in permutations(range(8)):
    tops = []
    for x in perm:
        i = bisect_left(tops, x)
        if i == len(tops):
            tops.append(x)
        else:
            tops[i] = x
    counts[len(tops)] += 1
assert all(entry(8, k) == counts[k] for k in range(4, 9))

def test(h, n):
    c = 2*n - isqrt(2*n*n) - 1  # floor((2-sqrt(2))*n)
    left, right = c-3, c+4
    start = left-h-2
    a = [entry(n, k) for k in range(start, right+h+3)]
    result = []
    for j in range(h+2):
        bad = next(((start+i, x < 0) for i, x in enumerate(a) if x <= 0), None)
        if bad is not None:
            print("nonpositive: n,depth,k,strictly_negative =", n, j, *bad, flush=True)
            return
        if j >= h:
            vals = []
            below3 = 0
            for k in range(left, right+1):
                i = k-start
                u, v, w = a[i-1:i+2]
                num, den = v*v, u*w
                below3 += num < 3*den
                if num < den:
                    print("NEGATIVE: n,depth,k =", n, j+1, k, flush=True)
                vals.append((10**12 * num // den, k))
            floor_min, k_min = min(vals)
            # If this passes, the minimizing site is unambiguous even before rounding.
            assert sum(v == floor_min for v, _ in vals) == 1
            result.append((k_min, floor_min, below3))
        if j <= h:
            a = [v*v-u*w for u, v, w in zip(a, a[1:], a[2:])]
            start += 1
    print(h, n, (left, right), *result, flush=True)

print("h n window : (argmin, floor(10^12 min R), #R<3) at depths h and h+1", flush=True)
for h in (6, 7, 8):
    n0 = central_n(h)
    for n in range(n0-2, n0+3):
        test(h, n)
```
