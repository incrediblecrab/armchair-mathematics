```python
from fractions import Fraction as Q
from math import gcd
import sympy as sp

x = sp.Symbol("x")
def cyclo(n):
    return sp.Poly(sp.cyclotomic_poly(n, x), x, domain=sp.ZZ)

families = [
    (10, 12, [4, 8, 16, 32, 64]),
    (24, 30, [6, 12, 18, 24, 36]),
]
resolved = []
for a, b, powers in families:
    f = cyclo(a) + cyclo(b)
    content, factors = f.factor_list()
    assert content == 1 and factors == [(f, 1)]
    print("Primitive irreducible base over Q:", (a,b), f.as_expr(), flush=True)

    # Capelli's binomial criterion over K=Q(alpha), where f(alpha)=0.
    # A simple nonzero root u mod ell embeds K in Q_ell by Hensel.
    # Thus a failed power test on u rules out that power in K itself.
    needed = {int(p) for k in powers for p in sp.factorint(k)}
    exceptional = any(k % 4 == 0 for k in powers)
    witnesses = {}
    coeff = list(map(int, f.all_coeffs()))
    def value_and_derivative(u, ell):
        v = w = 0
        for c in coeff:
            w = (w*u + v) % ell
            v = (v*u + c) % ell
        return v, w
    for ell in sp.primerange(5, 4000):
        for u in range(1, ell):
            v, deriv = value_and_derivative(u, ell)
            if v or not deriv:
                continue
            for p in sorted(needed):
                if p not in witnesses and (ell-1) % p == 0:
                    h = (ell-1)//p
                    z = pow(u, h, ell)
                    if z != 1:
                        witnesses[p] = (ell, u, deriv, u, h, z)
            if exceptional and "-4 fourth" not in witnesses:
                residue = (-u * pow(4, -1, ell)) % ell
                h = (ell-1)//gcd(4, ell-1)
                z = pow(residue, h, ell)
                if z != 1:
                    witnesses["-4 fourth"] = (ell, u, deriv, residue, h, z)
        if needed <= witnesses.keys() and (not exceptional or "-4 fourth" in witnesses):
            break
    print("Certificates (ell, root, derivative, tested residue, exponent, result):",
          witnesses, flush=True)
    assert needed <= witnesses.keys() and (not exceptional or "-4 fourth" in witnesses)

    for k in powers:
        n, m = a*k, b*k
        S = cyclo(n) + cyclo(m)
        assert S == f.compose(sp.Poly(x**k, x, domain=sp.ZZ))
        assert S.content() == 1 and S.LC() == 2
        resolved.append((n,m,S.degree()))
print("Remaining pairs certified irreducible and noncyclotomic:", sorted(resolved))
assert len(resolved) == 10 and 3303 + len(resolved) + 85 == 3398

# Exact inequalities supporting the all-index cutoff. For the zero-free
# disk, sum arcsin(r^j) over odd j, bounding j=1 and 3 separately.
r = Q(71,100)
R = 1/r
u, v, L = Q(4,5), Q(37,100), Q(51,50)
assert u-u**3/6 > r and v-v**3/6 > r**3
assert L**2*(1-r**10) > 1
arg_bound = u + v + L*r**5/(1-r**2)
assert arg_bound < Q(31,20)  # < pi/2
assert 4*(R-1/R)**2 < 3
assert 4*(Q(9,8)-Q(8,9)) < 1
assert Q(2*342,9)-72 == 4
print("Odd-index argument bound:", arg_bound, "< 31/20;",
      "4(R-1/R)^2 =", 4*(R-1/R)**2, "< 3;",
      "4(9/8-8/9) =", 4*(Q(9,8)-Q(8,9)), "< 1;",
      "resultant log lower bound at D=342 exceeds 4 > log(16).")
```
