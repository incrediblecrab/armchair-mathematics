```python
from math import comb
import sympy as S

# N_h counts two-step walks from 0 to a fixed vertex of weight h.
# For one allowed weight w, its diagonal contribution to N_(2l) is
# [x^w](1+x)^(n-2l) D(l). For two weights a,b=a+g of the same
# parity, the full count is [x^b](1+x)^(n-2l) B(l,g).
x = S.symbols("x")

def D(l):
    return comb(2*l, l)*x**l

def B(l, g):
    k = l - g//2
    cross = 2*comb(2*l, k)*x**(l+g//2) if 0 <= k <= 2*l else 0
    return (1+x**g)*D(l) + cross

def difference(l, p, q, base):
    # Remove the common factor (1+x)^(n-base) from N_(2l)-N_(2l+2).
    return S.expand((1+x)**(base-2*l)*p - (1+x)**(base-2*l-2)*q)

q24 = difference(1, D(1), D(2), 5)
q46 = difference(2, D(2), D(3), 11)
assert S.expand(q24-2*x*(1+x**3)) == 0
coeff = S.Poly(q46/x**2, x).all_coeffs()
assert coeff == [6, 22, 26, 10, 10, 26, 22, 6]
print("Single-weight N2-N4: (1+x)^(n-5) times", S.factor(q24))
print("Single-weight N4-N6: (1+x)^(n-11) times x^2 times coefficients", coeff)

for g, expected in [(2, 2*x*(1+x)*(1+x**4)), (4, 2*x*(1+x**7))]:
    q = difference(1, B(1,g), B(2,g), 5)
    assert S.expand(q-expected) == 0
    print("Both odd, gap", g, ": N2-N4 is [x^b](1+x)^(n-5) times", expected)
print("For even gap >=6, neither cross term contributes to N2 or N4.")

# After these positive differences, enumerate only the symbolic fringe:
# both odd require r<=1; mixed parity requires r<=2, and if r=2
# one of the attained weights 2,4 must be in L1. Here r=max min(w,n-w).
from itertools import combinations
for parity in (0, 1):
    # All ordering, distance-from-boundary and parity tests below are
    # identical for every n>=12 of this parity.
    n = 12 + parity
    fringe = [(1,"1"), (2,"2"), (n-2,"n-2"), (n-1,"n-1"), (n,"n")]
    remaining = []
    for (a, an), (b, bn) in combinations(fringe, 2):
        r = max(min(a,n-a), min(b,n-b))
        if a%2 == b%2 == 0 or (a%2 == b%2 == 1 and r >= 2):
            continue
        if a%2 != b%2 and r == 2 and not ({a,b} & {2,4}):
            continue
        remaining.append((an,bn))
    print("Remaining symbolic pairs, n mod 2 =", parity, remaining)

n = S.symbols("n", integer=True, positive=True)
for w in (1, 2):
    # Complementary weights {w,n-w}: N_n=k, whereas N_2 has
    # no cross terms for n>=12.
    gap = S.expand_func(2*S.binomial(n,w)-4*S.binomial(n-2,w-1))
    print("Complementary pair, w =", w, ": N_n-N_2 =", S.factor(gap))
print("For {2,n} with odd n>=13: N_4 =", comb(4,2), "and N_(n-2) =", 2)

# Surviving models use m=n+1 coordinates. In the even-weight subspace
# with weight-2 generators, layer i has weight 2i and theta1 has a
# weight-1 character. In the antipodal quotient with unit generators,
# theta1 has weight-2 characters; exactly i(m-i) coordinate pairs
# have odd intersection with a fixed support of size i.
m, i = S.symbols("m i", integer=True, positive=True)
for model, u in [
    ("even-weight subspace", 1-4*i/m),
    ("antipodal quotient", 1-4*i*(m-i)/(m*(m-1)))
]:
    score = S.factor(i**2*(1-u.subs(i,1))/(1-u))
    print(model, "score =", score, "; consecutive difference =",
          S.factor(score.subs(i,i+1)-score))
```
