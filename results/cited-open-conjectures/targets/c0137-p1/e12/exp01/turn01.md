```python
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp

x = sp.symbols("x")
cyclo = {
    sp.Poly(sp.cyclotomic_poly(n, x), x, domain=sp.ZZ): n
    for n in range(1, 129) if sp.totient(n) <= 8
}
# n <= 2*phi(n)^2 follows prime by prime from phi(n)^2/n >= 1/2.
bounds = [max(h for h in range(7, 12) if (h-7)**3 <= 2**j)
          for j in range(1, 5)]
print("integer power-sum bounds:", bounds)

def square_roots_transform(f):
    # G(z) = E(z)^2 - z O(z)^2, with f(x) = E(x^2) + x O(x^2).
    g = [0]*9
    for start, sign in ((0, 1), (1, -1)):
        a = f[start::2]
        for i, u in enumerate(a):
            for j, v in enumerate(a):
                g[start+i+j] += sign*u*v
    return g

total = 0
excluded = Counter()
cyclo_only = Counter()
unresolved = []
binoms3 = [comb(8, i)**3 for i in range(9)]
for s in product(*(range(-b, b+1) for b in bounds)):
    c = [1]
    for j in range(1, 5):
        h = -sum(c[i]*s[j-i-1] for i in range(j))
        if h % j:
            break
        c.append(h//j)
    if len(c) != 5:
        continue
    f = c + c[-2::-1]
    total += 1
    g, q = f, 1
    while q <= 1024:
        # |g_i| <= binom(8,i)*M(f)^q, so this is an exact
        # certificate for M(f)^3 >= 2, not a root approximation.
        if any(abs(u)**3 >= b*(1 << q) for u, b in zip(g, binoms3)):
            excluded[q] += 1
            break
        g, q = square_roots_transform(g), 2*q
    else:
        F = sp.Poly.from_list(f, gens=x, domain=sp.ZZ)
        content, fac = F.factor_list()
        assert content == 1 and sp.prod(P**e for P, e in fac) == F
        if all(P in cyclo for P, e in fac):
            cyclo_only[sum(e for P, e in fac)] += 1
        else:
            unresolved.append((f, [(P.all_coeffs(), e) for P, e in fac]))
print("Newton candidates:", total, "excluded by Graeffe exponent:", sorted(excluded.items()))
print("cyclotomic-only by number of factors with multiplicity:", sorted(cyclo_only.items()))
print("unresolved:", len(unresolved), unresolved[:10], flush=True)

for d0, end, k in [(8192, 92160, 6), (92160, 2**19, 7)]:
    b = 2**(k-2)
    U = Fraction(4*((k+1)*d0)**(b+2), 4**b)
    ceil_log2_U = ((U.numerator-1)//U.denominator).bit_length()
    exponent = 24*(b+2)
    print("large-D interval:", (d0,end), "ceil(log2 U) at start:", ceil_log2_U,
          "U^24 < 2^D:", U**24 < (1 << d0),
          "one-step growth < 2:", (d0+1)**exponent < 2*d0**exponent)
# For s=D^(1/3)>=80, s^3-24(2s^2+2s+2) has positive
# coefficients in s-80. This applies the logged tail bound directly.
y = sp.symbols("y")
print("tail margin at s=80+y:", sp.expand((80+y)**3-24*(2*(80+y)**2+2*(80+y)+2)))
```
