```python
from collections import Counter
from sympy import Poly, ZZ, cyclotomic_poly, divisors, primerange, symbols

x = symbols("x")

def subset_sums(*steps):
    s = [0]
    for h in steps:
        s += [i + h for i in s]
    return s

A = subset_sums(21, 33, 77)
B = subset_sums(3, 7, 11, 231)

def coefficients(p):
    return Counter(B + A + [p + i for i in A])

p = 257
D = p + 131
F = coefficients(p)
f = cyclotomic_poly(462, x, polys=True) + cyclotomic_poly(2*p, x, polys=True)
M = Poly((1+x)*(1+x**21)*(1+x**33)*(1+x**77), x, domain=ZZ)
assert M*f == Poly.from_dict({(i,): c for i, c in F.items()}, x, domain=ZZ)
assert sum(F.values()) == 32 and sum(c*c for c in F.values()) == 36
print("p=257: cyclotomic indices in gcd(f, x^136-1):",
      [d for d in divisors(136) if f.rem(cyclotomic_poly(d, x, polys=True)).is_zero])

# For EVERY p >= 257, the shifted A starts at p, while B ends at 252,
# at distance p+131-252 >= 136 from the leading term. Thus both end
# prefixes through 135, and the product coefficients through 135, are fixed.
K = 135
lo = tuple(F[i] for i in range(K+1))
hi = tuple(F[D-i] for i in range(K+1))
parameters = list(primerange(257, 5041)) + [5051, 5059]
for q in parameters:
    G = coefficients(q)
    assert all((G[i], G[q+131-i]) == (lo[i], hi[i]) for i in range(K+1))
print("identical end prefixes through", K, "for all", len(parameters), "listed parameters")

# State: low coefficients, high coefficients in reverse order, number of
# exceptional sites used, first index of departure from F (0 if none).
states = [((2,), (1,), 0, 0)]
last_alive = {}
for k in range(1, K+1):
    target = sum(lo[i]*hi[k-i] for i in range(k+1))
    nxt = []
    for L, R, used, first in states:
        residual = target - sum(L[i]*R[k-i] for i in range(1, k))
        for b in (-1, 0, 1, 2):
            a = residual - 2*b
            if a not in (-1, 0, 1, 2):
                continue
            cost = used + (a not in (0, 1)) + (b not in (0, 1))
            if cost > 1:
                continue
            departure = first or (k if (a, b) != (lo[k], hi[k]) else 0)
            nxt.append((L+(a,), R+(b,), cost, departure))
            if departure:
                last_alive[departure] = k
    states = nxt
    assert sum(first == 0 for _, _, _, first in states) == 1
    if len(states) == 1 and states[0][2] == 1:
        print("unique prefix with exception spent at depth", k)
        print("canonical exceptional sites:",
              [(i, lo[i], hi[i]) for i in range(1, k+1)
               if lo[i] not in (0,1) or hi[i] not in (0,1)])
        print("first departure -> last surviving depth:", sorted(last_alive.items()))
        print("Later distinct end pairs are binary and a+2*b determines both;"
              " at the middle the residual is 3*a.")
        break
else:
    print("surviving prefixes at depth", K, "by (first departure, exceptions spent):",
          sorted(Counter((s[3], s[2]) for s in states).items()))
```
