```python
import sympy as sp

x, y, q = sp.symbols("x y q")
row = {0: 1}
A = [sp.Integer(1)]
for n in range(1, 5):
    row = {
        k: row.get(k - 1, 0) + (x*k**2 + y*k)*row.get(k, 0)
        for k in range(n + 1)
    }
    A.append(sum(v*q**k for k, v in row.items()))

H = sp.Matrix([[A[i+j] for j in range(3)] for i in range(3)])
D = sp.Poly(H.det(), x, y, q)
H4 = H.subs({x: 1, y: 0, q: 4})
print("H at (1,0,4):", H4.tolist())
print("det at (1,0,4):", H4.det())
print("det at (1,0,q):", sp.factor(D.as_expr().subs({x: 1, y: 0})))
print("coefficient of x^2*y^0*q^4:", D.coeff_monomial(x**2*q**4))
```
