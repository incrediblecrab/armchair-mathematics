```python
import sympy as sp

x, y, q = sp.symbols("x y q")
row = {0: sp.Integer(1)}
M = [row[0]]
for n in range(1, 5):
    row = {
        k: row.get(k - 1, 0) + (x*k**2 + y*k)*row.get(k, 0)
        for k in range(n + 1)
    }
    M.append(sum(a*q**k for k, a in row.items()))

I = (0, 1, 2)
H = sp.Matrix([[M[i + j] for j in I] for i in I])
D = sp.Poly(H.det(), x, y, q, domain=sp.ZZ)
print("M_0 through M_4 at y=0:", [m.subs(y, 0).expand() for m in M])
print("D at y=0:", D.as_expr().subs(y, 0))
print("[x^2 y^0 q^4]D:", D.coeff_monomial((2, 0, 4)))
```
