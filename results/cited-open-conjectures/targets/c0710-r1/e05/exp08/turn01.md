```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import gcd, isqrt, prod
import sympy as sp

t = sp.symbols("t")
forms = {}
for sigma in product((-1, 1), repeat=4):
    x = y = sp.Poly(1, t)
    for j, sign in enumerate(sigma):
        b = sp.Poly(2*(t+j), t)
        x, y = b*x-sign*y, sign*x+b*y
    f = x*x-y*y
    assert not f.is_zero and f.degree() <= 7
    orient = 1 if f.LC() > 0 else -1
    coeff = tuple(orient*int(f.nth(d)) for d in range(8))
    forms.setdefault(coeff, sigma)
F = list(forms)

def primitive(p):
    g = gcd(*p)
    return tuple(c//g for c in p)

def evaluate(p, n):
    v = 0
    for c in reversed(p):
        v = v*n+c
    return v

@cache
def divisors(n):
    return tuple(map(int, sp.divisors(n)))

@cache
def positive_roots(p):
    # After removing powers of t, every positive integer root divides |p(0)|.
    d = next(i for i, c in enumerate(p) if c)
    p = p[d:]
    return tuple(n for n in divisors(abs(p[0])) if evaluate(p, n) == 0)

tested = 0
root_counts = Counter()
anchors = set()
for i, j in permutations(range(len(F)), 2):
    if primitive(F[i]) == primitive(F[j]):
        continue
    for k in range(2, 70):
        for h in range(1 if k % 2 else 2, k, 2):
            for sign in (-1, 1):
                p = primitive(tuple(k*b-sign*h*a for a, b in zip(F[i], F[j])))
                tested += 1
                for n in positive_roots(p):
                    root_counts[n] += 1
                    outer = abs(evaluate(F[i], n))
                    q, r = divmod(outer, k)
                    if q > 0 and r == 0:
                        assert abs(evaluate(F[j], n)) == h*q
                        anchors.add((n, i, j, k, h))

def square_hits(a, q, length):
    result = []
    for u in range(length):
        v = a+u*q
        if v >= 0 and (r := isqrt(v))**2 == v:
            result.append((u, r))
    return result

windows = {}
placements = 0
for n, i, j, k, h in sorted(anchors):
    H = 2*prod(4*(n+d)**2+1 for d in range(4))
    outer = abs(evaluate(F[i], n))
    q = outer//k
    assert (H-outer) % 2 == 0
    A = (H-outer)//2
    for u in (0, (k-h)//2, (k+h)//2, k):
        v = A+u*q
        assert v >= 0 and isqrt(v)**2 == v
    for s in range(k-69, 1):
        placements += 1
        windows.setdefault((q, A+s*q), (n, forms[F[i]], forms[F[j]], k, h, H, A, s))

benchmark = square_hits(1, 24, 71)
print("benchmark (index,root) through index 70:", benchmark)
print("sign classes, signed equations:", len(F), tested)
print("positive root incidences by t:", sorted(root_counts.items()))
print("integral anchors by t:", sorted(Counter(v[0] for v in anchors).items()))
print("anchor/window placements, distinct (q,a):", placements, len(windows))
hist = Counter()
best = None
for (q, a), provenance in sorted(windows.items()):
    hits = square_hits(a, q, 70)
    hist[len(hits)] += 1
    if best is None or len(hits) > len(best[-1]):
        best = (q, a, provenance, hits)
print("distinct windows by exact square count:", sorted(hist.items()))
print("best (q,a,(t,outer_sigma,inner_sigma,k,h,H,A,s),[(index,root)]):", best)
```
