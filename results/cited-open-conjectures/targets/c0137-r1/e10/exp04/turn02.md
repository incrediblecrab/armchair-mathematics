```python
from fractions import Fraction as F
from sympy import I, Poly, cyclotomic_poly, expand, factor, isprime, rem, symbols

x, A, B, C, U = symbols("x A B C U")
def H(y):
    return y**10+y**9-y**7-y**6-y**5-y**4-y**3+y+1

bases = {k: list(map(int, Poly(cyclotomic_poly(k, x), x).all_coeffs()))
         for k in (3, 7, 15, 35)}
def ev(k, z, mod=None):
    v = 0
    for c in bases[k]:
        v = v*z+c
        if mod is not None:
            v %= mod
    return v
def phi(k, p, z, mod):
    d = ev(k, z)
    w = ev(k, pow(z, p, d*mod), d*mod)
    assert w % d == 0
    return w//d
def delta(t, z):
    m = abs(H(-z))
    return (phi(15, 3*t+1, z, m)-phi(35, t+1, z, m)) % m
left = [t for t in range(12, 10001) if isprime(t+1) and isprime(3*t+1) and delta(t, 2)==0]
print("A survivors at 2 and their residues at -2:", [(t, delta(t, -2)) for t in left])

# An all-parameter check of the same necessary difference at a real root.
a, b = F(17, 20), F(4251, 5000)
lo = (1+a**3)*(1+a**35)/((1+b**7)*(1+b**15))
hi = (1+b**13)*(1+b**50)**3
print("sign H(a), sign H(b):", (H(a)>0)-(H(a)<0), (H(b)>0)-(H(b)<0))
print("floors after scaling by 100000: lower base ratio, 9/8, upper correction ratio:",
      [v*100000//1 for v in (lo, F(9,8), hi)])
assert H(a)*H(b)<0 and hi < F(9,8) < lo
for k, d, e in [(15,3,5),(35,5,7)]:
    f = cyclotomic_poly(k, -x)
    assert expand(f*(1+x**d)*(1+x**e)-(1+x)*(1+x**k)) == 0

# For 3|L use the entire orbit X=alpha*zeta_6^j of a root, not just alpha.
# On it X^p=A*X, and Phi_7(X^q)=C*Phi_7(B*X) by reciprocity.
def P(k, z):
    return sum(z**i for i in range(k))
G = P(7,x)*P(3,A*x) + C*P(3,x)*P(7,B*x)
R = Poly(rem(G, x**6-U, x), x)
print("B orbit remainder: [x^3], [x^4]-[x^3]:",
      R.nth(3), factor(R.nth(4)-R.nth(3)))
assert expand(R.nth(4)-R.nth(3)-C*B*(B**3-1)) == 0
def D(z):
    return z**12-z**8+z**6-z**4+1
print("D(0), D(i):", D(0), D(I))
f6 = x**2-x+1
print("D(zeta^j) for 3 not dividing j:",
      [rem(D(x**j), f6, x) for j in (1,2,4,5)])
print("Phi_7(zeta), Phi_7(zeta^5), Phi_3(zeta):",
      [rem(P(k,x**j), f6, x) for k,j in [(7,1),(7,5),(3,1)]])
```
