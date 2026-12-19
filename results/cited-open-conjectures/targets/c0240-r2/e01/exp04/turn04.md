```python
from math import comb
from collections import Counter

# Seek a reproducible finite certificate needing only one union bound:
# protect one point per distinct deficit of sizes 1,...,j, then count
# deletions of size <= j+1. At size j+1 each remaining deficit spoils
# at most one deletion. A matched hole is C minus its deletion.
def certificate(q, c):
    n = q*q + q + 1
    b = n-c
    h = c*q//(b+q)
    K = min(n*h, b*(2*h-1))
    u = b*(q+1)
    def M(i):
        if i == 0:
            return 0
        bounds = [n-1]
        for a in (b, c):
            if a > i:
                bounds.append(a*(a-1)//(a-i))
        if u > n*i:
            bounds.append((n*q*b*c-u*u)//(u-n*i)**2)
        if q > i:
            bounds.append((c*(c-1)-q*(q+1))//((q+1-i)*(q-i)))
        return min(bounds)
    best = -1
    for j in range(11):
        f = c-M(j)
        if f < 0:
            continue
        good = sum(comb(f,d) for d in range(j+1))
        good += max(0, comb(f,j+1)-M(j+1))
        best = max(best, good)
        if good >= K:
            return j, good-K
    return None, best-K

hist = Counter()
missed = []
tightest = None
for q in range(7,32):
    n = q*q+q+1
    for c in range(2*q+1,n-1):
        j, margin = certificate(q,c)
        if j is None:
            missed.append((q,c,margin))
        else:
            hist[j] += 1
            case = (margin,q,c,j)
            tightest = case if tightest is None else min(tightest,case)
print("7<=q<=31, b>=2; counts by protection depth:", sorted(hist.items()))
print("least certified surplus (surplus,q,c,j):", tightest)
print("unresolved (q,c,surplus):", missed)

# Check the endpoint inequalities for the uniform q>=32 argument.
# Their left-minus-right polynomials, expanded in x=q-32, have
# nonnegative coefficients, so this is not extrapolation.
from sympy import symbols, Poly, expand
x = symbols("x")
q = 32+x
n = q*q+q+1
for meaning, gap in [
    ("b>=n/4 implies b(q+1)>=6n", q+1-24),
    ("at most c/2 deficits of size <=3 by line variance", (q+1)**2-32*q),
    ("f>=c/2 implies binom(f,3)>=2cq, since f>=q+1", q-1-24),
    ("b<=n/4: binom(f,2)-(n-1)>=2nq for f>=n/2", n-10-16*q),
]:
    p = Poly(expand(gap),x)
    assert all(v >= 0 for v in p.all_coeffs())
    print(meaning, ":", p.as_expr())
```
