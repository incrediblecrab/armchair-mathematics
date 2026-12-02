```python
from collections import Counter
from math import gcd, prod
import sympy as s

# Test whether any cyclotomic order can occur anywhere in this same family.
# For z primitive of order d, set t=z+1/z and u=z^p+1/z^p.
# F_p(z)=0 implies (2*t-1)*u=t, including at the removable poles t=0,1.
# If d/5 < j <= 5*d/24 is coprime to d, replace z by exp(2*pi*i*j/d).
# Then 2/5 < t < 2/3 and |u| <= 2, so 2*|2*t-1| < t rules out d.
#
# Inclusion-exclusion counts such j as phi(d)/120 with error < 2^omega(d).
# For >=7 prime divisors, phi(d)/2^omega(d) >= 720. For <=6,
# d/phi(d) <= 30030/5760, so absence of j implies d <= 40040.
first = [2, 3, 5, 7, 11, 13, 17]
assert prod(q-1 for q in first) == 720 * 2**7
bound = s.Rational(prod(first[:6]), prod(q-1 for q in first[:6])) * 120 * 2**6
assert bound == 40040
survivors = [
    d for d in range(1, int(bound)+1)
    if not any(gcd(j, d) == 1 for j in range(d//5+1, 5*d//24+1))
]
print("orders surviving interval test:", len(survivors), survivors, flush=True)

x = s.symbols("x")
matches = {}
for d in survivors:
    phi = s.Poly(s.cyclotomic_poly(d, x, polys=True), x, domain=s.ZZ)
    # Every prime p>=5 either represents a unit or is a prime divisor of d.
    residues = {k for k in range(d) if gcd(k, d) == 1}
    residues.update(int(q % d) for q in s.factorint(d) if q >= 5)
    for k in sorted(residues):
        coeff = Counter()
        for i in (1, -1):
            for h in (k, -k):
                coeff[(i+h) % d] += 2
        for i in (1, -1, k, -k):
            coeff[i % d] -= 1
        L = s.Poly.from_dict({(i,): c for i, c in coeff.items() if c}, x, domain=s.ZZ)
        if L.rem(phi).is_zero:
            matches.setdefault(d, []).append(k)
print("exact zero remainders for (2*t-1)*u-t, by order and prime residue:", matches)

# At t=0 or 1 use the original quotient, not its cleared numerator.
# D_p(2*cos(theta))=2*cos(p*theta), so D'_p at these two points is +/-p.
# The trace polynomial G_p=D_p/t+(D_p-1)/(t-1) thus evaluates to 1+/-p.
P = s.symbols("P")
for k in (1, 5, 7, 11):
    G0 = 1 + P * (-1)**((k-1)//2)
    G1 = 1 + P * (1 if k % 6 == 1 else -1)
    print("p mod 12:", k, "G_p(0), G_p(1):", G0, G1)
```
