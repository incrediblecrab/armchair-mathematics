```python
from collections import Counter
from itertools import product
from math import isqrt
import sympy as s

x = s.symbols("x")
first, second = (0, 3, 5, 6), (7, 1, 2, 4)
S = 10**22

def theta(k, b, h):
    sizes = [k-3*b, b, b, b]
    Q = s.zeros(7)
    for i, mask in enumerate(first):
        for j, size in enumerate(sizes):
            Q[i, j] = size
        for j in range(3):
            if mask & (1 << j):
                Q[i, 4+j] = h[j]
                Q[4+j, i] = 2*sizes[i]
    for j in range(4, 7):
        Q[j, j] = 1
    p = Q.charpoly(x).as_poly()
    roots = [iv for iv, mult in p.intervals(eps=s.Rational(1, 10**19))
             for _ in range(mult)]
    assert len(roots) == 7
    roots.append((s.Integer(k), s.Integer(k)))
    roots.sort()
    # The odd block supplies k; omitted eigenvalues of A+I are 0 or 1.
    return roots[-2], p

def edge_terms(k, b, h, r):
    counts = Counter({0: k-4*b})
    for masks, n in [(first, b-r), (second, r)]:
        for mask in masks:
            counts[sum(v for j, v in enumerate(h) if mask & (1 << j))] += n
    classes = [(t, n, k-1+t) for t, n in counts.items() if n]
    terms = Counter()
    for i, (t, n, d) in enumerate(classes):
        terms[d*d] += n*(n-1)
        terms[4*b*d] += 2*n*t
        for _, m, e in classes[:i]:
            terms[d*e] += 2*n*m
    return {d: c for d, c in terms.items() if c}

def enclose(terms):
    lo = hi = 0
    for d, c in terms.items():
        z = (S*c)**2
        a = isqrt(z//d)
        lo += a
        hi += a + (a*a*d != z)
    return s.Rational(lo, S), s.Rational(hi, S)

def bracket(lo, hi):
    u = 10**9
    return f"[{s.floor(u*lo)},{s.ceiling(u*hi)}]/{u}"

ks = (4, 5, 8, 12, 16, 24, 32, 64, 256)
hs = ((1,1,1), (1,2,7), (2,3,13), (3,7,23), (8,8,8),
      (1,1,64), (1,32,64), (32,64,64))
results = []
winners = Counter()
above = cases = 0
for k, h in product(ks, hs):
    for b in sorted({1, max(1, k//8), k//4}):
        (tl, tu), p = theta(k, b, h)
        intervals = [enclose(edge_terms(k, b, h, r)) for r in range(b+1)]
        cases += len(intervals)
        r = min(range(b+1), key=lambda i: intervals[i][1])
        unique = all(intervals[r][1] < lo for i, (lo, _) in enumerate(intervals) if i != r)
        lo, hi = min(iv[0] for iv in intervals), intervals[r][1]
        results.append((lo-tu, hi-tl, k, b, h, r))
        label = "all first" if r == 0 else "all second" if r == b else "mixed"
        winners[label if unique else "unresolved tie"] += 1
        if tl > k:
            above += 1
        if b == 1 and h == (1,1,1) and k in (4,16,64,256):
            print("fixed attachments: k, minimizing r, gap:", k, r, bracket(lo-tu, hi-tl))
        if k == 4 and b == 1 and h in ((1,1,1), (8,8,8)):
            print("k=4, b=1, h=", h, "theta:", bracket(tl, tu),
                  "even quotient polynomial:", s.factor(p.as_expr()))
            for i in range(2):
                print("r =", i, "R =", s.expand(sum(c/s.sqrt(d) for d,c in edge_terms(k,b,h,i).items())))
best = min(results, key=lambda a: a[1])
print("tuples:", len(results), "batch counts tested:", cases,
      "strictly positive:", sum(1 for a in results if a[0] > 0),
      "theta strictly above k:", above, "minimizers:", dict(winners))
print("smallest gap:", bracket(*best[:2]), "(k,b,h,r):", best[2:])
print("smallest uniquely certified:", all(best[1] < a[0] for a in results if a is not best))
```
