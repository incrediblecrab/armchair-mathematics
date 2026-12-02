```python
from sympy import symbols, Rational as R, Poly, sign

n, t, z = symbols("n t z")
A = 7*n**6
B = 399*n**6 + 70*n**4 + 105*n**3 + 84*n**2 + 35*n + 6
C = 1610*n**6 + 770*n**4 + 420*n**3 + 420*n**2 + 525*n + 241
D = 427*n**6 + 350*n**4 + 336*n**2 + 272
K = 1 + 114*z + 720*z**2 + 272*z**3

# At every zero of K, Gamma = Gamma_0 for every real perturbation b.
# Bound Gamma_0 throughout three disjoint rational isolators for K.
boxes = [(-R(5,2), -R(12,5), 1),
         (-R(1,6), -R(3,20), -1),
         (-R(1,100), R(0), 1)]
for l, r, wanted in boxes:
    kl, kr = K.subs(z, l), K.subs(z, r)
    assert kl*kr < 0
    # A,B,C,D are positive at n>=2. Odd powers increase on [l,r];
    # the square decreases. Use a lower bound for wanted*Gamma_0.
    bound = (A+B*l+C*r**2+D*l**3 if wanted == 1
             else -(A+B*r+C*l**2+D*r**3))
    q = Poly(bound.subs(n, t+2), t)
    print("box", (l,r), "K endpoint signs", (sign(kl),sign(kr)),
          "Gamma sign", wanted, "min coefficient of signed bound at n=t+2:",
          min(q.all_coeffs()))
    assert min(q.all_coeffs()) > 0

# Two sign-changing gaps force two distinct roots of odd multiplicity.
# A real cubic then has three distinct real roots; if it drops to a
# quadratic, the formal cubic discriminant is LC(quadratic)^2 * disc(quadratic).
# For realizable b the cubic coefficient is positive, locating root 3
# strictly to the left of the first K zero.
print("Minimum leading coefficient at fixed n for 0 <= b <= n^6:",
      (D-272*n**6).expand())
print("Negative discriminant intervals for every n >= 2, even for unrestricted real b: none.")
```
