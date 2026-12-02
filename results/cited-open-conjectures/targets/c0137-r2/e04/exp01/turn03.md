```python
import ctypes.util
import shutil
import sympy as s

t, u, w, k = s.symbols("t u w k")
G = (2*t + 1)*u + t
A = -t/(2*t + 1)

# Classify all possible root-of-unity traces without bounding the order.
# Odd order: z -> z^2.  Order twice odd: z -> -z^2.
# Order divisible by 4: z -> -z.  In each case this is a conjugation
# of z and acts by the same trace map on z^p since p is odd.
for name, g in [
    ("odd", lambda v: v*v - 2),
    ("twice odd", lambda v: 2 - v*v),
    ("multiple of four", lambda v: -v),
]:
    transformed = s.expand((2*g(t)+1)*g(u) + g(t))
    R = s.Poly(s.resultant(G, transformed, u), t, domain=s.ZZ)
    print("order class:", name, "trace eliminant:", s.factor(R.as_expr()))
    for h, e in R.factor_list()[1]:
        d = h.degree()
        x = s.Symbol("x")
        lift = s.Poly(s.cancel(x**d * h.as_expr().subs(t, x+1/x)), x)
        # phi(m) >= sqrt(m/2); only monic irreducible cyclotomics can occur.
        orders = [m for m in range(1, 2*(2*d)**2 + 1)
                  if lift.rem(s.Poly(s.cyclotomic_poly(m, x), x)).is_zero]
        allowed = [m for m in orders if
                   (m % 2 == 1 if name == "odd" else
                    m % 4 == 2 if name == "twice odd" else m % 4 == 0)]
        print(" ", h.as_expr(), "orders in class:", allowed)

# Necessary quartic for a repeated trace root, from
# (t^2-4)(L'_p)^2 = p^2(L_p^2-4) and tangency L'_p=A'.
J = s.factor(s.cancel((2*t+1)**4 *
             ((t*t-4)*s.diff(A,t)**2-k**2*(A*A-4))))
B = (2*t+1)**2*(3*t+2)*(5*t+2)
assert s.expand(J - (k*k*B + t*t-4)) == 0
print("tangency quartic:", k*k*s.factor(B) + t*t - 4)
print("centered terms:", s.factor(B.subs(t,w-1)),
      s.factor((t*t-4).subs(t,w-1)), "J(-1):", s.factor(J.subs(t,-1)))
# If |w|>=1 then |2w-1|>=|w|, |3w-1|>=2|w|,
# |5w-3|>=2|w|, while |(w-3)(w+1)|<=8|w|^2.

P = lambda z: s.Poly(z, t, domain=s.ZZ)
a, b = P(2), P(t)
X = P(t)
for p in range(2, 102):
    a, b = b, X*b-a
    if p < 5 or not s.isprime(p):
        continue
    T = ((2*X+1)*b+X).exquo(X*(X+1))
    assert T.eval(0) == 1 + (-1)**((p-1)//2)*p
    assert T.eval(-1) != 0 and T.eval(-2) == T.eval(2) == 2
    assert (X**2-4)*b.diff()**2 == p*p*(b**2-4)
    if p < 20:
        print("p, p mod 3, T(-1), T(0):", p, p%3, T.eval(-1), T.eval(0))

print("native libraries:", {k: ctypes.util.find_library(k)
                             for k in ("flint", "ntl", "pari", "gmp")})
print("native algebra executables:", {k: shutil.which(k)
                                      for k in ("gp", "sage", "Singular")})
```
