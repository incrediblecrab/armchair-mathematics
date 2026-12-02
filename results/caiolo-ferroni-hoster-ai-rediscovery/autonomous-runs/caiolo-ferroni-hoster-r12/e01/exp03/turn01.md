```python
from math import comb
import sympy as sp

q = sp.symbols("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, 0*Q
R = 7

# Propositions 4.6–4.7: A H* = Z in the incidence algebra,
# with A_i=(-1)^i(1+x+...+x^i) and Z_i=(-x)^i.
B = [[one]]
for n in range(1, R+1):
    B.append([one] + [B[n-1][i-1] + Q**i*B[n-1][i]
                      for i in range(1, n)] + [one])

F = [[one]]
def add_AF(h, i, f, multiplier):
    for j, c in enumerate(f):
        v = (-1)**i * multiplier * c
        for a in range(i+1):
            h[j+a] += v

def check(h, r):
    assert h[r].is_zero and h[:r] == h[:r][::-1]
    return h[:r]

for r in range(1, R+1):
    h = [zero]*r + [(-1)**r * one]
    for i in range(1, r+1):
        add_AF(h, i, F[r-i], -B[r][i])
    F.append(check(h, r))

def deleted(r, s):
    h = F[r][:] + [zero]
    for i in range(1, s+1):
        add_AF(h, i, F[r-i], B[s][i])
    return check(h, r)

def gamma(h):
    d = len(h)-1
    rem = h[:]
    g = []
    for i in range(d//2+1):
        c = rem[i]
        g.append(c)
        for j in range(d-2*i+1):
            rem[i+j] -= comb(d-2*i, j)*c
    assert all(v.is_zero for v in rem)
    return g

h = deleted(5, 2)
c, b, a = [v.eval(2) for v in gamma(h)]
print("control (5,2,2): H* ascending =", [v.eval(2) for v in h],
      "gamma ascending =", (c,b,a), "disc =", b*b-4*a*c)

for s in range(R):
    g = gamma(deleted(R, s))
    d, c, b, a = g  # G(t) = a t^3 + b t^2 + c t + d
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    assert not D.is_zero
    shifted = D.shift(2)  # D(2+u), so a positive constant and no
                           # negative coefficient exclude roots on q >= 2.
    cs = shifted.all_coeffs()
    print("r=7 s=", s, "G ascending at q=2:", [v.eval(2) for v in g],
          "deg(D):", D.degree(), "D(2):", shifted.TC(),
          "negative shifted coefficients:", sum(1 for v in cs if v < 0),
          "min shifted coefficient:", min(cs), flush=True)
    if shifted.TC() <= 0 or any(v < 0 for v in cs):
        print("D root isolation on [2,infinity):",
              D.intervals(inf=2, eps=sp.Rational(1, 100000)), flush=True)
```
