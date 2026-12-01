```python
from functools import cache
from itertools import accumulate
from math import comb
from sympy import Poly, ZZ, symbols

q = 32
m = q**4
N = m**4
x = symbols("x")
X = Poly(x, x, domain=ZZ)
one = X**0
zero = 0 * X

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

@cache
def old_flags(d, s, ranks):
    if not ranks:
        return 1
    r = ranks[-1]
    return sum(gaussian(d, k) * comb(s, r-k) * old_flags(k, r-k, ranks[:-1])
               for k in range(max(0, r-s), min(r, d)+1))

def new_flags(ranks):
    count = old_flags(8, m, ranks)
    if 4 in ranks:
        # Distinct marked graphs share no old rank-4 flat: a difference
        # has kernel dimension <=3, or <=2 when the mark is shared.
        # Remove flags ending at absorbed flats, then add the graph flags.
        count += N * (old_flags(4, 1, ranks[:-1]) - old_flags(4, 1, ranks))
    return count

def compositions(n):
    if n == 0:
        yield ()
    for k in range(1, n+1):
        for tail in compositions(n-k):
            yield (k,) + tail

# A word w denotes the incidence function counting chains with rank
# jumps w. Convolution concatenates words, since the split flat is unique.
words = [w for n in range(6) for w in compositions(n)]

def multiply(a, b):
    return {w: sum((a[w[:i]] * b[w[i:]] for i in range(len(w)+1)), zero)
            for w in words}

def inverse(a):
    assert a[()] in (one, -one)
    b = {(): a[()]}
    for w in words[1:]:
        b[w] = -b[()] * sum((a[w[:i]] * b[w[i:]]
                              for i in range(1, len(w)+1)), zero)
    return b

def rev(a):
    return {w: Poly.from_list([a[w].nth(i) for i in range(sum(w)+1)],
                              gens=x, domain=ZZ) for w in words}

zeta = {w: one if len(w) <= 1 else zero for w in words}
chi = multiply(inverse(zeta), rev(zeta))
kernel = {w: (-1)**sum(w) * p for w, p in rev(chi).items()}
bar = {w: p.exquo(X-one) if w else -one for w, p in kernel.items()}
H = {w: -p for w, p in inverse(bar).items()}

P = sum((H[w] * new_flags(tuple(accumulate(w))[:-1])
         for w in compositions(5)), zero)
a = P.nth(0)
b = P.nth(1) - 4*a
c = P.nth(2) - 6*a - 2*b
assert P == a*(one+X)**4 + b*X*(one+X)**2 + c*X**2
print("coefficients, low to high:", P.all_coeffs()[::-1])
print("a, b, c:", a, b, c)
print("b^2 - 4ac:", b*b - 4*a*c)
print("real root count (exact):", P.count_roots())
```
