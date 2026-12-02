```python
import sympy as s

q = s.symbols("q", positive=True)
t = s.symbols("t")

# Distance-layer matrix of the split Cayley hexagon of order (q,q).
L = s.zeros(7)
for i in range(6):
    L[i, i+1] = q + 1 if i == 0 else q
    L[i+1, i] = q + 1 if i == 5 else 1

p = t * (t**2 - (q+1)**2) * (t**2 - 3*q) * (t**2 - q)
assert s.expand(L.charpoly(t).as_expr() - p) == 0
print("Layer characteristic polynomial:", p)
theta = s.sqrt(3*q)

u = [s.S.One, theta/(q+1)]
for i in range(1, 6):
    u.append(s.factor((theta*u[i] - u[i-1])/q))
assert s.simplify(theta*u[6] - (q+1)*u[5]) == 0

B = {i: s.factor(i**2/(1-u[i])) for i in (4, 5, 6)}
for i in B:
    print(f"i={i}: u={u[i]}, B={B[i]}, limit={s.limit(B[i], q, s.oo)}")

# Signs of these exact gaps certify B4 < 64/3, B5 < 25, B6 >= 32.
for label, gap in [
    ("1/q^2 - u4", 1/q**2 - u[4]),
    ("1/4 - 1/q^2", s.Rational(1, 4) - 1/q**2),
    ("-u5", -u[5]),
    ("B6 - 32", B[6] - 32),
]:
    print(label, "=", s.factor(gap))
```
