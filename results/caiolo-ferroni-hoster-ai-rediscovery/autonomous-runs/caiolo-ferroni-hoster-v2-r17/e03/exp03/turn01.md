```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as s

q = s.symbols("q")
def P(a):
    return s.Poly(a, q, domain=s.ZZ)

@cache
def gaussian(n, k):
    if k == 0 or k == n:
        return P(1)
    return gaussian(n-1, k-1) + P(q**k)*gaussian(n-1, k)

def flag_gamma(r):
    size = 1 << (r-1)
    f, through = [], []
    for mask in range(size):
        j = 0
        count = P(1)
        for k in range(1, r):
            if mask & (1 << (k-1)):
                count *= gaussian(r-j, k-j)
                j = k
        f.append(count)
        through.append(count.exquo(gaussian(r, 1)) if mask & 1 else P(0))
    def transform(v):
        v = v[:]
        for bit in (1 << i for i in range(r-1)):
            for mask in range(size):
                if mask & bit:
                    v[mask] -= v[mask ^ bit]
        g = [P(0) for _ in range(3)]
        for omitted in range(size//2):
            if not (omitted & (omitted << 1)):
                g[omitted.bit_count()] += v[(size-1) ^ omitted]
        return g
    return transform(f), transform(through)

# Independent signed kernel recurrence. Coefficients in x are polynomials in q.
@cache
def U(r):
    if r == 0:
        return (P(1),)
    out = [P(0) for _ in range(r)] + [P(1)]
    for j in range(1, r+1):
        for i, v in enumerate(U(r-j)):
            term = gaussian(r, j)*v
            for k in range(j+1):
                out[i+k] -= term
    assert out.pop().is_zero
    return tuple(out)

def check_shift(name, poly):
    shifted = poly.shift(2)
    print(name, "degree", poly.degree(), "value at 2", shifted.nth(0),
          "negative coefficients in q-2", sum(int(c < 0) for c in map(int, shifted.coeffs())))

for r, sharp in [(5, Fraction(1,2)), (6, Fraction(4,5))]:
    g, h = flag_gamma(r)
    assert h == flag_gamma(r-1)[0]
    for i in range(r):
        xi = sum((g[k]*comb(r-1-2*k, i-k) for k in range(3)
                  if 0 <= i-k <= r-1-2*k), P(0))
        assert xi == (-1)**r * U(r)[i]
    A,B,C = g
    a,b,c = h
    # V*A(m) + Uc*C(m) = W*B(m), identically in the deleted count m.
    # AM-GM then bounds 4*A(m)*C(m)/B(m)^2 by W^2/(Uc*V).
    Uc, V, W = B*a-A*b, C*b-B*c, C*a-A*c
    assert V*A + Uc*C == W*B and V*a + Uc*c == W*b
    cap = s.factor(s.cancel(W.as_expr()**2 / (Uc*V).as_expr()))
    print("\nrank", r, "gamma(full)", [s.factor(z.as_expr()) for z in g])
    print("gamma lost per point", [s.factor(z.as_expr()) for z in h])
    print("ratio cap", cap)
    print("gap from asymptotic target", s.factor(s.Rational(sharp.numerator,sharp.denominator)-cap))
    M = P((q-1)**(r-1))
    for name,z in zip("ABC",g):
        check_shift(name+" full", z)
    for name,z,d in zip("ABC",g,h):
        check_shift(name+" maximally thinned", z-M*d)
    for name,z in [("Uc",Uc),("V",V),("W",W),
                   ("sharp.numerator*Uc*V - sharp.denominator*W^2",
                    sharp.numerator*Uc*V - sharp.denominator*W*W)]:
        check_shift(name,z)
    for Q in (2,7,16,101):
        total = int(gaussian(r,1).eval(Q))
        maxdel = (Q-1)**(r-1)
        u,v = int(Uc.eval(Q)), int(V.eval(Q))
        gg, hh = [[int(z.eval(Q)) for z in row] for row in (g,h)]
        numer,denom = v*gg[0]-u*gg[2], v*hh[0]-u*hh[2]
        candidates = {0,maxdel}
        if denom:
            near = numer//denom
            candidates.update(i for i in (near,near+1) if 0 <= i <= maxdel)
        def values(m):
            A0,B0,C0 = (z-m*d for z,d in zip(gg,hh))
            return Fraction(4*A0*C0,B0*B0), (A0,B0,C0), B0*B0-4*A0*C0
        best = max(candidates, key=lambda m: values(m)[0])
        ratio, gam, disc = values(best)
        print("q",Q,"points",total,"deleted",best,"allowed",maxdel,
              "max ratio",ratio, "gamma and discriminant" if Q == 2 else "",
              (gam,disc) if Q == 2 else "")
```
