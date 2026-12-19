```python
from collections import Counter
from fractions import Fraction
from math import isqrt
import sympy as sp

# W includes only edges of A, with the root degree increased by one.
W, h, L = sp.symbols("W h L", real=True)
a, b = sp.symbols("a b", positive=True)  # 1/sqrt(d_x), 1/sqrt(d_y)
q = 1 / sp.sqrt(2)
cap_R = W + a*q + (L-2)/2 + q
root_slack = sp.expand(cap_R - ((L+h)/2 + sp.sqrt(2)-1))
assert sp.simplify(root_slack - (W + a*q - h/2 - q)) == 0
assert sp.simplify(root_slack.subs({W: 0, h: 0, a: 1})) == 0
replacement_W = q + (h-1)/2  # h >= 1
bridge_drop = W - replacement_W + (a-q)*b
assert sp.simplify(bridge_drop - root_slack - (q-a)*(q-b)) == 0
print("cap slack:", root_slack, "; bridge correction: (q-a)(q-b)")

# For w>0, e=n-d-w-5. Check the coefficient after using
# w^2 < 10 M (n-d), M<6, and d^2(n-d)<=4n^3/27.
n0, d0, w0 = sp.symbols("n d w", integer=True)
print("5w+10e =", sp.expand(5*w0 + 10*(n0-d0-w0-5)))
assert sp.expand(4*n0**3 - 27*d0**2*(n0-d0) -
                 (n0-3*d0)**2*(4*n0-3*d0)) == 0
coef_sq = Fraction(6**2 * 60 * 4, 27)
print("sqrt(n) coefficient squared:", coef_sq, "<", 18**2)
# n<42+18 sqrt(n) implies (n-42)^2-324n<0 for n>=42.
poly = lambda n: (n-42)**2 - 324*n
print("cutoff certificate at 404:", poly(404), "forward difference:", poly(405)-poly(404))

stage = Counter()
first_rejection = Counter()
survivors = []
for n in range(4, 512):
    for d in range(3, n):
        # Strict lower bounds r^2>n-1 and 11rd>n^2.
        lo = max(isqrt(n-1)+1, n*n//(11*d)+1)
        hi = (n-d+2)//2
        for r in range(lo, hi+1):
            stage["before local M bound"] += 1
            w = max(0, 2*r-7)
            e = n-d-2*r+2
            assert e >= 0
            if w:
                t = min(w*d, 5*w+10*e)
                if 2*((n-w)*t+d*w*w) >= 11*d*t:
                    continue
            elif 2*n >= 11*d:
                continue
            stage["before uniform-k test"] += 1
            # A single failed j defeats this k, not the entire triple.
            failed_j = []
            for k in (0, 1, 2):
                bad = next((j for j in range(1, d+1)
                            if (2*n*(2*j*d+k*(j+d)))**2
                            < (4*r+11*k)**2*j*d*(j+d)**2), None)
                if bad is None:
                    first_rejection[k] += 1
                    break
                failed_j.append(bad)
            else:
                survivors.append((n, d, r, tuple(failed_j)))

print("stage counts:", dict(stage), "rejected by first successful k:", dict(first_rejection))
print("survivors (n,d,r; first failing j for each k):", survivors)
expected = {(9,3,4), (11,3,5), (12,4,5), (13,3,6)}
actual = {(n,d,r) for n,d,r,_ in survivors}
print("missing:", sorted(expected-actual), "unexpected:", sorted(actual-expected))

# Exact rational S bounds: 1/sqrt(3)>4/7 and 1/sqrt(2)<5/7.
assert 49 > 3*4**2 and 49 < 2*5**2
for n, d, r, _ in survivors:
    leaves = n-2*r+2
    edges = n*d//2
    if d == 3:
        leaf_sq, inner_sq = Fraction(9,49), Fraction(1,49)
    elif d == 4:
        leaf_sq, inner_sq = Fraction(1,4), Fraction(9,196)
    else:
        print("not covered by final certificates:", (n,d,r))
        continue
    S_bound = leaves*leaf_sq + (edges-leaves)*inner_sq
    print((n,d,r), "S <=", S_bound, "; n-2r =", n-2*r,
          "; certified 2(R-r) >=", n-2*r-S_bound)
```
