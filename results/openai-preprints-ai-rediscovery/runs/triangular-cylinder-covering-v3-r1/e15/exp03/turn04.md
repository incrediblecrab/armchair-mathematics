```python
import sympy as S
from math import comb

t = S.symbols("t")
# q = 1/8 - |x|^2. The coarse test is r*h(q/r-1), extended by
# zero below q=r and by q above q=2r. Subtract consecutive coarse
# tests to obtain nonnegative tests localized to dyadic corner layers.
chi = S.integrate(630*t**4*(1-t)**4, t)
assert chi.subs(t, 0) == 0 and chi.subs(t, 1) == 1
h = S.expand((1+t)*chi)
for j in range(5):
    assert S.diff(h, t, j).subs(t, 0) == 0
    assert S.diff(h-(1+t), t, j).subs(t, 1) == 0

def bernstein_cap(p):
    caps = []
    for k in range(16):
        a = S.Poly(p.subs(t, (t+k)/16), t)
        n = a.degree()
        for i in range(n+1):
            caps.append(abs(sum(a.nth(j)*S.Rational(comb(i,j), comb(n,j))
                                for j in range(i+1))))
    return max(caps)

caps = {}
for j in range(1,5):
    cap = bernstein_cap(S.diff(h, t, j))
    caps[j] = S.ceiling(cap)
    print("order", j, "Bernstein bound", cap, "integer cap", caps[j])

# On the transition layer, along x+l*v, |q'| <= |v|, |q''| = 2|v|^2.
# For r <= 1, these bound |F''| and |F''''| by C_j |v|^j/r^(j-1).
C2 = caps[2] + 2*caps[1]
C4 = caps[4] + 12*caps[3] + 12*caps[2]
print("directional derivative constants", C2, C4)

# Normalized mid-square law has density 4. For q(z)<=3r,
# (1/4-|z1|)+(1/4-|z2|)<=12r; four corner triangles suffice.
corner_mass = 4*4*S.Rational(1,2)*12**2
# For speed <= V, V>=1, and s*V <= r/4, compare H(F,s) with its
# second-order limit; Taylor remainder for both symmetric averages,
# plus 4 times the reference average from the Jacobian 1-4s^2.
err = 2*corner_mass*C4/24 + 2*(2+corner_mass*C2)
print("bound on single-height error / (V^4*s^2/r)", err)

# If a layer at r=2^-j is seen by a translated leftover point,
# its original q is in [r/2,9r/2]. At most four levels charge it.
assert 2**3 <= 9 < 2**4
k = 8  # height s(r)=k*w*sqrt(r)
charge = S.Rational(4*4 + 3, k*k)  # includes the terminal remainder
print("total leftover charge coefficient / w^-2", charge)
print("retained excess coefficient in cost", S.Rational(1,2)-charge/2)
```
