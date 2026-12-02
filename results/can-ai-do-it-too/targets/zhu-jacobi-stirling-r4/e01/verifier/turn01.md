```python
import sympy as s

x, y, q = s.symbols("x y q")
row = {0: 1}
A = [s.Integer(1)]
for n in range(1, 5):
    row = {k: row.get(k - 1, 0) + (x*k**2 + y*k)*row.get(k, 0)
           for k in range(n + 1)}
    A.append(sum(v*q**k for k, v in row.items()))

H = s.Matrix([[A[i + j] for j in range(3)] for i in range(3)])
D = s.Poly(H.det(), x, y, q)
H4 = H.subs({x: 1, y: 0, q: 4})
print("A at x=1,y=0:", [a.subs({x: 1, y: 0}).expand() for a in A])
print("H at (1,0,4):", H4.tolist(), "det:", H4.det())
print("D at x=1,y=0:", D.as_expr().subs({x: 1, y: 0}).factor())
print("Coefficient of x^2 y^0 q^4 in D:", D.coeff_monomial(x**2*q**4))
```
