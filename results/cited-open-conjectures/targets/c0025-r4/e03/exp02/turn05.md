```python
import sympy as s

q, t, k = s.symbols("q t k")
a, b = q**2 - 1, q**6 - 1
L, U, V = q**2 - q + 1, q**2 + q + 1, q**4 - q**2 + 1
G = q**12 * a * b * (q**8 + q**4 + 1)
rows = []

def stratum(label, m, c, n, families):
    # For a fixed semisimple part, count all q^(2n) unipotents in C(s).
    assert s.cancel(sum(j / C for j, C in families) - q**(2*n) / c) == 0
    rows.extend((label, s.factor(m*j), s.factor(C)) for j, C in families)

for c, m in [
    (L**2, q*(q-2)*a/24),
    ((q-1)**2*U, (q-3)*(q**3-q**2-q-5)/12),
    (a*L, (q-1)*(q**3-q**2-q-1)/4),
    (V, q**2*a/4),
    (a*U, (q-1)*(q**3+q**2+q-1)/4),
    ((q+1)**2*L, (q-1)*(q**3-q**2+q-3)/12),
    (U**2, q*(q+2)*a/24),
]:
    stratum("regular semisimple", m, c, 0, [(1,c)])

for z, f, m, n in [
    ((q-1)*U, q, (q**3-q**2-q-3)/2, 1),
    ((q+1)*L, q, (q-1)*(q**2+1)/2, 1),
    (q-1, q**3, (q-3)/2, 3),
    (q+1, q**3, (q-1)/2, 3),
]:
    c = z*f*(f**2-1)
    stratum("A1 factors", m, c, n, [(1,c),(1,z*f)])

for eps in [-1,1]:
    z = q**2 + eps*q + 1
    c = z*q**3*a*(q**3-eps)
    stratum("A2 factor", q*(q+eps)/2, c, 3,
            [(1,c),(1,q**3*(q**3-eps)),(1,q**2*z)])

c_inv = q**4*a*b
stratum("involution part", 1, c_inv, 4,
        [(1,c_inv),(1,q**4*a),(1,q**4*b),(2,2*q**4)])
stratum("pure unipotent", 1, G, 12, [(1,C) for C in
        [G, q**12*b, q**10*a, 2*q**8*U, 2*q**8*L, q**6, q**4]])

mass = s.cancel(sum(m/c for _,m,c in rows))
classes = s.expand(sum(m for _,m,_ in rows))
assert mass == 1 and classes == q**4+q**3+q**2+q+6

odd = []
for label, m, c in rows:
    assert min(s.Poly(m.subs(q,k+3),k).all_coeffs()) >= 0
    for r in range(1,24,2):
        coeffs = s.Poly(m.subs(q,24*k+r),k).all_coeffs()
        assert all(s.denom(x) == 1 for x in coeffs)
    parity = s.Poly(c.subs(q,2*k+1),k,modulus=2).as_expr()
    assert parity in (0,1)
    if parity == 1:
        odd.append((label,m,c))

print("unrestricted mass:",mass,"; number of classes:",classes)
print("odd families (type, multiplicity, centralizer order):")
for row in odd:
    print(*row,sep=" ; ")

delta = s.cancel(sum(m/c for _,m,c in odd))
S, C = t**2+t+1, t**2-t+1
dt = t**2*(t**2-1)*(t**2+2)/(3*S**2*C) + t/S + (t+1)/t**3
assert s.cancel(dt.subs(t,q**2)-delta) == 0
P = s.Poly(s.cancel(3*t**3*S**2*C*(dt-s.Rational(1,3))),t)
assert min(P.all_coeffs()) > 0
print("3*t^3*S^2*C*(delta-1/3) =",P.as_expr())
num, den = s.fraction(s.cancel(-s.diff(dt,t)))
assert all(min(s.Poly(p.subs(t,k+9),k).all_coeffs()) > 0 for p in (num,den))
print("strictly decreasing for t=q^2 >= 9; limit:",s.limit(dt,t,s.oo))
for v in [3,5,7,9]:
    g, val = G.subs(q,v), delta.subs(q,v)
    D = g*val
    assert s.denom(D) == 1
    print("q, degree, |G|, delta, D, 325D-89|G|:",
          v,g/c_inv.subs(q,v),g,val,D,325*D-89*g)
```
