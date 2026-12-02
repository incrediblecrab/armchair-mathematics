```python
from itertools import product
import sympy as s

x, y = s.symbols("x y")
F = (1-x)*(1+y+y**2) + (1-x*y**2)*(1+x+x**2)
A = 2+x**2
B = 1-2*x-x**2-x**3
assert s.expand(F - (A + (1-x)*y + B*y**2)) == 0
# At y=x^p, F=(1-x^3)S. The three coefficient blocks are disjoint for p>=5.
norm2 = sum(int(c)**2 for c in s.Poly(F, x, y).coeffs())
print("F blocks:", A, 1-x, B, "squared coefficient norm:", norm2)

# Direct binary-power sextic divisor test beyond the paper's index bound.
p = 173
assert s.isprime(p) and s.isprime(2*p+1)
X = s.Poly(x, x, domain=s.ZZ)
one = X**0
S = s.cyclotomic_poly(3*p, x, polys=True) + s.cyclotomic_poly(2*p+1, x, polys=True)
assert s.Poly(F.subs(y, x**p), x) == (one-X**3)*S

tested, hits = 0, []
for mid in product((-1, 0, 1), repeat=5):
    if mid == mid[::-1]:
        continue
    f = s.Poly.from_list([1, *mid, 1], x, domain=s.ZZ)
    z, b, e = one, X, p
    while e:
        if e & 1:
            z = (z*b).rem(f)
        b = (b*b).rem(f)
        e >>= 1
    r = ((X-1)*(1+z+z*z) + (X*z*z-1)*(1+X+X*X)).rem(f)
    if r.is_zero and S.rem(f).is_zero:
        hits.append(f.as_expr())
    if f == X**6 + X + 1:
        print("sample sextic:", f.as_expr(), "numerator remainder:", r.as_expr())
    tested += 1
print("indices:", (3*p, 2*p+1), "sextics tested:", tested, "divisors:", hits)

# Uniform test: a nonreciprocal unit factor of S could be reversed to give
# W != F, with endpoints 2,-1 and W*rev(W) = F*rev(F).
# Enumerate the possible endpoint coefficients of such an integer W.
L = (2, 0, 1, 0)
R = (-1, -1, -2, 1)
targets = [sum(L[j]*R[i-j] for j in range(i+1)) for i in range(4)]
print("first four autocorrelation coefficients:", targets)
pairs = list(product(range(-3, 4), repeat=2))
states = [((2,), (-1,), norm2-5)]
for i in range(1, 4):
    nxt = []
    for lo, hi, budget in states:
        known = sum(lo[j]*hi[i-j] for j in range(1, i))
        for a, b in pairs:
            cost = a*a + b*b
            if cost <= budget and known - a + 2*b == targets[i]:
                nxt.append((lo+(a,), hi+(b,), budget-cost))
    states = nxt
    print("depth", i, "(low prefix, reversed high prefix, remaining norm):", states)
assert states == [(L, R, 2)]

# At each depth 4 <= i < p, F's new pair is (0,0). If all earlier
# pairs match, the new pair therefore satisfies -a+2b=0.
gap = [(a,b) for a,b in pairs if a*a+b*b <= 2 and -a+2*b == 0]
print("possible pair anywhere in the gap:", gap)
assert gap == [(0,0)]

# deg(F)=2p+3, so only two pairs remain, at depths p and p+1.
# Subtract the known prefix product; its possible x^5 term cancels
# even at p=5. The target increment is (1-x)*rev(B) mod x^2.
b0, b1 = R[:2]
target = (b0, b1-b0)
tails = []
for a,b,c,d in product((-1,0,1), repeat=4):
    if a*a+b*b+c*c+d*d != 2:
        continue
    if (b0*a+2*b, b1*a+b0*c+2*d) == target:
        tails.append(((a,b), (c,d)))
print("middle target:", target, "possible final pairs:", tails)
assert tails == [((1,0),(-1,0))]
```
