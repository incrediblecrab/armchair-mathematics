```python
from collections import Counter
from fractions import Fraction
from math import isqrt
import sympy as sp

W, h, L = sp.symbols("W h L", real=True)
a, b = sp.symbols("a b", positive=True)
q = 1 / sp.sqrt(2)
cap_R = W + a*q + (L-2)/2 + q
root_slack = W + a*q - h/2 - q
assert sp.simplify(cap_R - (L+h)/2 - sp.sqrt(2) + 1 - root_slack) == 0
assert sp.simplify(root_slack.subs({W: 0, h: 0, a: 1})) == 0
bridge_drop = W - (q + (h-1)/2) + (a-q)*b  # h >= 1
assert sp.simplify(bridge_drop - root_slack - (q-a)*(q-b)) == 0
print("cap slack:", root_slack, "; bridge correction: (q-a)(q-b)")

N, D, w = sp.symbols("n d w", integer=True)
e = N-D-w-5  # w>0
assert sp.expand(10*(N-D) - (5*w+10*e) - (5*w+50)) == 0
difference = 4*N**3 - 27*D**2*(N-D)
print("degree-product certificate:", sp.factor(difference))
assert sp.expand(difference - (2*N-3*D)**2*(N+3*D)) == 0
coef_sq = Fraction(36*60*4, 27)
assert coef_sq < 18**2
poly = lambda n: (n-42)**2 - 324*n
assert poly(404) > 0 and poly(405)-poly(404) > 0
print("coefficient squared:", coef_sq, "; cutoff polynomial at 404:", poly(404),
      "; forward difference there:", poly(405)-poly(404))

stage = Counter()
rejected = Counter()
survivors = []
for n in range(4, 512):
    for d in range(3, n):
        lo = max(isqrt(n-1)+1, n*n//(11*d)+1)
        hi = (n-d+2)//2
        for r in range(lo, hi+1):
            stage["before local M"] += 1
            w = max(0, 2*r-7)
            e = n-d-2*r+2
            assert e >= 0
            if w:
                t = min(w*d, 5*w+10*e)
                if 2*((n-w)*t+d*w*w) >= 11*d*t:
                    continue
            elif 2*n >= 11*d:
                continue
            stage["before uniform k"] += 1
            witnesses = []
            for k in (0, 1, 2):
                bad_j = next((j for j in range(1, d+1)
                              if (2*n*(2*j*d+k*(j+d)))**2
                              < (4*r+11*k)**2*j*d*(j+d)**2), None)
                if bad_j is None:  # This one k works for every j.
                    rejected[k] += 1
                    break
                witnesses.append(bad_j)
            else:
                survivors.append((n, d, r, tuple(witnesses)))

print("stage counts:", dict(stage), "; first successful k:", dict(sorted(rejected.items())))
print("survivors (n,d,r; first failing j for k=0,1,2):", survivors)
expected = {(9,3,4), (11,3,5), (12,4,5), (13,3,6)}
actual = {row[:3] for row in survivors}
print("missing:", sorted(expected-actual), "; unexpected:", sorted(actual-expected))

# Exact relaxations: 1/sqrt(3)>4/7 and 1/sqrt(2)<5/7.
assert 3*4**2 < 49 < 2*5**2
for n, d, r, _ in survivors:
    leaves, edges = n-2*r+2, n*d//2
    if d == 3:
        leaf_sq, inner_sq = Fraction(9,49), Fraction(1,49)
    elif d == 4:
        leaf_sq, inner_sq = Fraction(1,4), Fraction(9,196)
    else:
        print("not covered by final certificate:", (n,d,r))
        continue
    bound = leaves*leaf_sq + (edges-leaves)*inner_sq
    print((n,d,r), "S <=", bound, "; n-2r =", n-2*r,
          "; 2(R-r) >=", n-2*r-bound)
```
