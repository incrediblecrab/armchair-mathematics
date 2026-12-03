```python
import sympy as s

q, t, k = s.symbols("q t k")
a, b = q**2 - 1, q**6 - 1
minus, plus, cycl12 = q**2-q+1, q**2+q+1, q**4-q**2+1
G = q**12 * a * b * (q**8+q**4+1)
rows = []

def stratum(label, m, c, n, families):
    # For one semisimple class, the unipotents in its centralizer
    # must account for exactly q^(2n) elements, including the identity.
    assert s.cancel(sum(j*C**-1 for j,C in families) - q**(2*n)/c) == 0
    rows.extend((label, s.factor(m*j), s.factor(C)) for j,C in families)

for c,m in [
    (minus**2, q*(q-2)*a/24),
    ((q-1)**2*plus, (q-3)*(q**3-q**2-q-5)/12),
    (a*minus, (q-1)*(q**3-q**2-q-1)/4),
    (cycl12, q**2*a/4),
    (a*plus, (q-1)*(q**3+q**2+q-1)/4),
    ((q+1)**2*minus, (q-1)*(q**3-q**2+q-3)/12),
    (plus**2, q*(q+2)*a/24),
]:
    stratum("torus", m, c, 0, [(1,c)])

for label,z,f,m,n in [
    ("A1", (q-1)*plus, q, (q**3-q**2-q-3)/2, 1),
    ("A1", (q+1)*minus, q, (q-1)*(q**2+1)/2, 1),
    ("3A1", q-1, q**3, (q-3)/2, 3),
    ("3A1", q+1, q**3, (q-1)/2, 3),
]:
    c = z*f*(f**2-1)
    stratum(label, m, c, n, [(1,c),(1,z*f)])

for eps in [-1,1]:
    z = q**2+eps*q+1
    c = z*q**3*a*(q**3-eps)
    stratum("A2", q*(q+eps)/2, c, 3,
            [(1,c),(1,q**3*(q**3-eps)),(1,q**2*z)])

c = q**4*a*b
stratum("involution part", 1, c, 4,
        [(1,c),(1,q**4*a),(1,q**4*b),(2,2*q**4)])
stratum("unipotent", 1, G, 12, [(1,C) for C in
        [G, q**12*b, q**10*a, 2*q**8*plus, 2*q**8*minus, q**6, q**4]])

mass = s.cancel(sum(m/c for _,m,c in rows))
classes = s.expand(sum(m for _,m,_ in rows))
assert mass == 1 and classes == q**4+q**3+q**2+q+6
print("unrestricted class mass =", mass, "; number of classes =", classes)

odd = []
for label,m,c in rows:
    # Denominators of multiplicities divide 24: check all odd residues,
    # including powers of 3, without assuming that q is prime.
    for r in range(1,24,2):
        assert s.Poly(m.subs(q,24*k+r),k).is_ZZ
    parity = s.Poly(c.subs(q,2*k+1),k,modulus=2)
    assert parity.degree() <= 0
    if parity.as_expr() == 1:
        odd.append((label,m,c))
print("all odd-centralizer families (type, multiplicity, centralizer order):")
for row in odd:
    print(*row, sep=" ; ")

delta = s.cancel(sum(m/c for _,m,c in odd))
S, C = t**2+t+1, t**2-t+1
dt = t**2*(t**2-1)*(t**2+2)/(3*S**2*C) + t/S + (t+1)/t**3
assert s.cancel(dt.subs(t,q**2)-delta) == 0
P = s.Poly(s.cancel(3*t**3*S**2*C*(dt-s.Rational(1,3))),t)
assert min(P.all_coeffs()) > 0
print("with t=q^2, 3*t^3*S^2*C*(delta-1/3) =", P.as_expr())
num,den = s.fraction(s.cancel(-s.diff(dt,t)))
for p in (num,den):
    assert min(s.Poly(p.subs(t,k+9),k).all_coeffs()) > 0
print("strictly decreasing for t>=9; limit =", s.limit(dt,t,s.oo))
for v in [3,5,7,9]:
    g, val = G.subs(q,v), delta.subs(q,v)
    D = g*val
    assert D.is_Integer
    print("q, delta, D, 325D-89|G|:",v,val,D,325*D-89*g)
```
