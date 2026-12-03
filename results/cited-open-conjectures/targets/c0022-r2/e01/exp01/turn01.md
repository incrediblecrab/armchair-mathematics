```python
import sympy as s

q = s.symbols("q", positive=True)
x, r = s.symbols("x r")
b = [q + 1] + [q]*5 + [0]
c = [0] + [1]*5 + [q + 1]
L = s.zeros(7)
for i in range(7):
    L[i, i] = q + 1 - b[i] - c[i]
    if i < 6:
        L[i, i+1] = b[i]
    if i > 0:
        L[i, i-1] = c[i]

chi = L.charpoly(x).as_expr()
assert s.expand(chi - x*(x**2-(q+1)**2)*(x**2-3*q)*(x**2-q)) == 0
print("Layer characteristic polynomial:", s.factor(chi))
print("Valency squared minus 3q, at q=r+2:", s.expand(((q+1)**2-3*q).subs(q, r+2)))

t = s.sqrt(3*q)
u = [s.Integer(1), t/(q+1)]
for i in range(1, 6):
    u.append(s.factor((t*u[i] - c[i]*u[i-1])/b[i]))
assert all(s.simplify(e) == 0 for e in L*s.Matrix(u) - t*s.Matrix(u))
R = {i: s.factor(i**2/(1-u[i])) for i in (4, 5, 6)}
for i in R:
    print(f"i={i}: u={u[i]}, R={R[i]}, R at q=2: {R[i].subs(q, 2)}")

# Certify u4 < 1/4, u5 < 0, and R6 >= 32 for every q=r+2, r>=0.
def shifted_certificate(expr):
    return s.Poly(s.cancel(expr).subs(q, r+2), r)

p4 = shifted_certificate(q**2*(q+1)*(1-4*u[4]))
p6 = shifted_certificate((q**3+1)*(R[6]-32))
assert min(p4.all_coeffs()) >= 0 and p4.eval(0) > 0
assert s.simplify(-q**3*(q+1)*u[5] - t) == 0
assert min(p6.all_coeffs()) >= 0
print("q^2(q+1)(1-4u4) =", p4.as_expr())
print("-q^3(q+1)u5 =", t)
print("(q^3+1)(R6-32) =", p6.as_expr())
print("Winning score in (2):", s.factor((1-u[1])*R[6]))
```
