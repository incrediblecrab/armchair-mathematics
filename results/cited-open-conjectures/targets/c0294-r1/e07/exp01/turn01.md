```python
from fractions import Fraction as F
from functools import cache
from math import comb

@cache
def root_tail(m, h):
    # At a maximizer with the fewest interior Bernoulli parameters, all
    # interior parameters coincide: at fixed pair sum the CDF is affine
    # in the pair product. Enumerate the resulting laws, including endpoints.
    best = F(int(m % 2 == 0 and m // 2 <= h))
    for ones in range(min(h, m // 2) + 1):
        for free in range(1, m - ones + 1):
            a, b = m - 2 * ones, 2 * free
            if not 0 < a < b:
                continue
            jmax = min(free, h - ones)
            num = sum(comb(free, j) * a**j * (b-a)**(free-j)
                      for j in range(jmax + 1))
            best = max(best, F(num, b**free))
    fair = F(sum(comb(m, i) for i in range(h+1)), 2**m)
    assert best == fair, (m, h, best, fair)
    return best

def sq4(n, degree_sum, m):
    # Exact minimum of sum (2*d-m)^2 at fixed integer degree sum.
    d, j = divmod(degree_sum, n)
    return (n-j)*(2*d-m)**2 + j*(2*d+2-m)**2

def cut(c, k, t):
    n, m, s = c*k, (c-1)*k, k-1
    total = n*m//2
    q, j = divmod(t, c)
    missing = (c-j)*comb(q, 2) + j*comb(q+1, 2)
    cap = comb(t, 2) - missing + s*t
    # On a source side these are indegrees; on a sink side use outdegrees.
    # Convexity puts the optimal sum at the cap or nearest the mean.
    return min(F(sq4(t, x, m) + sq4(n-t, total-x, m), 4)
               for x in {min(cap, t*m//2), min(cap, (t*m+1)//2)})

def certificate(c, k):
    n, m = c*k, (c-1)*k
    A = F(n*m, 4)
    B = cut(c, k, 1)
    cuts = [(t, cut(c, k, t)) for t in range(3, (n-k+1)//2+1)]
    D = min(x for t, x in cuts)
    p = min(F(1), 2*n*root_tail(m, k-1))
    # If all selections failed k-connectivity, E[S] would be at least lb.
    lb = D - max(D-B, 0)*p
    return A, B, D, p, lb, cuts

print("Pair selections: c | E upper | singleton | all (size, cut bound) | p upper | all-fail lower | good probability lower")
for c in range(5, 11):
    A, B, D, p, lb, cuts = certificate(c, 2)
    print(c, A, B, " ".join(f"{t}:{x}" for t,x in cuts), p, lb, max(0,(lb-A)/D), sep=" | ")
    if c == 6:
        assert (A, B, [x for t,x in cuts], p, lb) == (30, 20, [36,36,36], F(33,128), F(255,8))

print("\nLarger k, uniform in r: c k | variance upper | singleton | nonsingleton (minimizing t) | p upper | all-fail minus variance")
for c, ks in [(5, [*range(3,25),26]), (6, range(3,10)),
              (7, range(3,7)), (8, [3,4])]:
    for k in ks:
        A, B, D, p, lb, cuts = certificate(c, k)
        print(c, k, "|", A, "|", B, "|", D, [t for t,x in cuts if x==D],
              "|", p, "|", lb-A)
```
