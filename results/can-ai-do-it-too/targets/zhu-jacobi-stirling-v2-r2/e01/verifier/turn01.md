```python
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
rows = [[1]]
for n in range(1, 5):
    prev = rows[-1]
    row = [0] * (n + 1)
    for k, value in enumerate(prev):
        row[k] += (x*k**2 + y*k) * value
        row[k + 1] += value
    rows.append(row)

A = [sum(value*q**k for k, value in enumerate(row)) for row in rows]
H = Matrix([[A[i + j] for j in range(3)] for i in range(3)])
D = Poly(H.det(), x, y, q)
H4 = H.subs({x: 1, y: 0, q: 4})

print("H at (1,0,4):", H4.tolist())
print("integer determinant:", H4.det())
print("minor at (x,y)=(1,0):", D.as_expr().subs({x: 1, y: 0}))
print("coefficient of x^2*y^0*q^4:", D.coeff_monomial(x**2*q**4))
```
