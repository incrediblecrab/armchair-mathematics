```python
import sympy as sp

x, y, q = sp.symbols("x y q")
row = {0: sp.Integer(1)}
A = [row[0]]
for n in range(1, 5):
    row = {
        k: row.get(k - 1, 0) + (x*k**2 + y*k)*row.get(k, 0)
        for k in range(n + 1)
    }
    A.append(sum(value*q**k for k, value in row.items()))

H = sp.Matrix([[A[i + j] for j in range(3)] for i in range(3)])
D = sp.Poly(H.det(), x, y, q, domain=sp.ZZ)
print("A_0 through A_4 at y=0:", [a.subs(y, 0).expand() for a in A])
print("det at y=0:", D.as_expr().subs(y, 0))
print("[x^2 y^0 q^4] det:", D.coeff_monomial((2, 0, 4)))
```
