REPORT:
**The genus-21 search gives \(\nu_7(D_{21})=7\), not 8, and \(\nu_5(D_{21})=10\).** Both predictions of Conjecture 1.2(iii) hold at this genus. There is no counterexample among the 966,467 admissible top-degree tuples.

| Prime \(p\) | Maximum denominator exponent \(e\) | Tuples attaining it, up to permutation | Witness | Exact reduced integral \(I\) |
|---|---:|---:|---|---|
| 7 | 7 | 11,569 | \(\langle\tau_3^7\tau_{47}\rangle_{21}\) | \(4418012802473031180821050067/120479517427809172526284573778110568202240000000\) |
| 5 | 10 | 14,046 | \(\langle\tau_2^{10}\tau_{51}\rangle_{21}\) | \(1125762250421116420697957/3957899992093555549970357739847680000000000\) |

For each witness, \(p^e I\equiv 1\pmod p\), certifying the lower bound. The upper bounds come from exhaustion, not from the witnesses or the Minkowski bound: every nonzero integral in the definition has \(\sum_i(a_i-1)=60\), so sorting the positive integers \(a_i-1\) gives exactly one partition of 60. Off-degree integrals are zero and have denominator 1.

The complete time-limited reproduction is the Python/GMP block in Turn 2; its exact DVV enumeration took 24.96 seconds. Its counts, indexed from denominator exponent 0 upward, were:

```text
p=7: 105152 75161 119602 171503 205053 170872 107555 11569
p=5:  15750  6225  13428  26740  52839 101412 173024 232148 217808 113047 14046
```

For readability, this is a standalone reference version of the same enumeration. It uses ordinary Python memoization instead of the faster packed table from Turn 2.

```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

def ordered(t):
    return tuple(sorted(t))

@cache
def N(t):
    # N = 24^g g! I times the product of (2d+1)!! over the marks.
    n = len(t)
    g, rem = divmod(sum(t) - n + 3, 3)
    if not n or rem or g < 0 or 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return factorial(n-3) * prod(map(odd, t)) // prod(map(factorial, t))
    if n == 1:
        return odd(t[0])

    d, u = t[0], t[1:]
    if d == 1:
        return 3 * (2*g - 2 + len(u)) * N(u)
    groups = tuple(Counter(u).items())
    z = 0
    for v, m in groups:
        if d + v > 0:
            i = u.index(v)
            z += m*(2*v+1)*N(ordered(u[:i] + u[i+1:] + (v+d-1,)))
    if d == 0:
        return z

    for r in range(d-1):
        z += 12*g*N(ordered(u + (r, d-2-r)))

    twice_split = 0
    for counts in product(*(range(m+1) for v, m in groups)):
        w = sum((v-1)*k for (v, m), k in zip(groups, counts))
        first_r = (-w-2) % 3
        if first_r > d-2:
            continue
        left = tuple(v for (v, m), k in zip(groups, counts) for _ in range(k))
        right = tuple(v for (v, m), k in zip(groups, counts) for _ in range(m-k))
        mult = prod(comb(m, k) for (v, m), k in zip(groups, counts))
        for r in range(first_r, d-1, 3):
            j = (w+r+2)//3
            if 0 <= j <= g:
                twice_split += (mult * comb(g, j) * N(ordered(left + (r,)))
                                * N(ordered(right + (d-2-r,))))
    assert twice_split % 2 == 0
    return z + twice_split//2

def partitions(w, low=1):
    yield (w,)
    for k in range(low, w//2 + 1):
        for tail in partitions(w-k, k):
            yield (k,) + tail

def valuation(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

scale = 24**21 * factorial(21)
hist = {5: Counter(), 7: Counter()}
for lam in partitions(60):
    t = tuple(k+1 for k in lam)
    I = Fraction(N(t), scale * prod(map(odd, t)))
    for p, prediction in ((5, 10), (7, 7)):
        e = valuation(I.denominator, p)
        if e > prediction:
            raise SystemExit(f"EXCESS: p={p}, e={e}, tuple={t}, I={I}")
        hist[p][e] += 1

for p, h in hist.items():
    assert sum(h.values()) == 966467
    print(p, max(h), [h[e] for e in range(max(h)+1)])
```
