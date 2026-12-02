```python
import sympy as sp

q, u = sp.symbols("q u")
s = (q + 1)*(q**2 + 1)
h = q**2 + q + 1
p = (q**2 + 1)*h

def bent_flags(extra_singletons=0):
    # For q >= 5 the only empty lines project to isotropic directions;
    # the only singleton lines have square norm direction and centered level 0.
    n = q**3*(q + 1)/2
    empty = q**2*(q**2 - 1)/2
    single = q**4*(q + 1)/2 + extra_singletons
    L = q**3*s - empty - single
    I = n*s - single
    # Each nonspanning affine plane has precisely one full line as trace.
    # Its base direction is the perpendicular of an isotropic line in F_q^3.
    M = q**2*(q + 1)
    f = {
        (): 1, (1,): n, (2,): L, (1, 2): I,
        (3,): q**2*p - M, (1, 3): n*p - q*M,
        (2, 3): L*h - M, (1, 2, 3): I*h - q*M,
    }
    # Every affine hyperplane is spanned.
    ext = (q*s, s, h, q + 1)
    for T, v in list(f.items()):
        f[T + (4,)] = v*ext[T[-1] if T else 0]
    return f

def gamma(f):
    def H(x):
        Q = [(-1)**j * sum(x**i for i in range(j+1)) for j in range(6)]
        R = [(-x)**j for j in range(6)]
        ans = 0
        for T, count in f.items():
            ranks = (0,) + T
            weight = sp.prod(-Q[b-a] for a, b in zip(ranks, ranks[1:]))
            gap = 5-ranks[-1]
            ans += count*weight*(R[gap]-Q[gap])
        return sp.expand(ans)
    A, C, h1 = map(H, (0, -1, 1))
    B = sp.expand((h1-16*A-C)/4)
    def beta(T):
        return sum((-1)**(len(T)-len(U))*v for U, v in f.items()
                   if set(U).issubset(T))
    check = (beta((1,2,3,4)), sum(beta(T) for T in ((2,3,4),(1,3,4),(1,2,4))),
             beta((2,4)))
    assert all(sp.expand(a-b) == 0 for a,b in zip((A,B,C),check))
    return A,B,C

A,B,C = gamma(bent_flags())
for t, expected in ((5,(3559346,4537462,518971)), (7,(115732947,90790893,7076721))):
    assert tuple(v.subs(q,t) for v in (A,B,C)) == expected
assert tuple(v.subs(q,3) for v in gamma(bent_flags(81))) == (14569,44988,9493)
for label, v in zip("ABC", (A,B,C)):
    print(label, "=", sp.factor(v))
margin = sp.factor(B**2-8*A*C)
print("B^2-8AC =", margin)
num, den = sp.fraction(margin)
fac, factors = sp.factor_list(num)
print("factor sign check for q >= 5; prefactor =", fac/den)
for F, power in factors:
    coeff = sp.Poly(F.subs(q, u+5),u).all_coeffs()[::-1]
    print("factor =", F, "power =", power, "ascending shifted coefficients =", coeff)
    assert all(c >= 0 for c in coeff) and coeff[0] > 0
assert fac/den > 0
J = sp.cancel(4*A*C/B**2)
print("4AC/B^2 at infinity:", sp.series(J,q,sp.oo,3))
```
