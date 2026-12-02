```python
from functools import cache
from math import factorial
from operator import mul

@cache
def C(n):
    v = [1]
    for h in range(1, n + 1):
        b = n + 1 - h
        v = [h * x + b * y for x, y in zip(v + [0], [0] + v)]
    return tuple(v)

def product_coeff(a, b, k):
    lo = max(0, k + 1 - len(b))
    hi = min(k + 1, len(a))
    if lo >= hi:
        return 0
    return sum(map(mul, a[lo:hi], b[k + 1 - hi:k + 1 - lo][::-1]))

def direct_det(p, q, s, r, moment):
    dp = [0] * (1 << r)
    dp[0] = 1
    for mask in range((1 << r) - 1):
        i = mask.bit_count()
        for j in range(r):
            bit = 1 << j
            if not (mask & bit):
                term = dp[mask] * moment(s + p*i + q*j)
                dp[mask | bit] += -term if (mask >> (j+1)).bit_count() % 2 else term
    return dp[-1]

def scan(p, q):
    @cache
    def T(r, s):
        if r == 0:
            return (1,)
        if r == 1:
            return C(s)
        a, b = T(r-1, s), T(r-1, s+p+q)
        c, d = T(r-1, s+p), T(r-1, s+q)
        den = T(r-2, s+p+q)
        assert den[0] > 0
        D = r*s + (p+q)*r*(r-1)//2
        half = []
        for k in range(D//2 + 1):
            num = product_coeff(a, b, k) - product_coeff(c, d, k)
            n = min(k, len(den)-1)
            if n:
                num -= sum(map(mul, den[1:n+1], half[k-n:k][::-1]))
            coeff, rem = divmod(num, den[0])
            assert rem == 0, (p, q, s, r, k)
            half.append(coeff)
        return tuple(half + half[:(D+1)//2][::-1])

    totals = [0, 0, 0, 0]
    for s in (0, 9):
        for r in (q, q+1, q+2):
            v = T(r, s)
            D = r*s + (p+q)*r*(r-1)//2
            assert len(v) == D+1
            assert v[0] == direct_det(p, q, s, r, factorial)
            assert sum(v) == direct_det(p, q, s, r, lambda n: (n+1)**n)
            half = v[:D//2+1]
            neg = sum(x < 0 for x in v)
            zero = v.count(0)
            rising = all(x < y for x, y in zip(half, half[1:]))
            repeats = r*r - len({s+p*i+q*j for i in range(r) for j in range(r)})
            print((p, q, s, r), "D", D, "half_count", len(half),
                  "negative", neg, "zero", zero, "strict_rise", rising,
                  "repeated_cells_beyond_first", repeats,
                  "mid_mod_1000000007", half[-1] % 1000000007, flush=True)
            if neg:
                k = next(i for i, x in enumerate(half) if x < 0)
                print("CERTIFICATE I,J,k,c_k:", tuple(range(0, p*r, p)),
                      tuple(range(s, s+q*r, q)), k, v[k], flush=True)
            if (p, q, s, r) == (2, 5, 0, 6):
                print("First collision example: k,c_k =", D//2, half[-1], flush=True)
            for i, count in enumerate((len(half), len(v), neg, zero)):
                totals[i] += count
    T.cache_clear()
    return totals

results = [scan(p, q) for p, q in ((2, 5), (3, 7), (4, 7))]
print("Totals (through midpoint, full, negative, zero):",
      tuple(map(sum, zip(*results))))
```
