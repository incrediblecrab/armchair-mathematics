```python
import sympy as s

def row_polynomials(x, y, q):
    row = {0: 1}
    A = [1]
    for n in range(1, 5):
        row = {
            k: row.get(k - 1, 0) + (x*k**2 + y*k)*row.get(k, 0)
            for k in range(n + 1)
        }
        A.append(sum(v*q**k for k, v in row.items()))
    return A

def hankel(A):
    return s.Matrix([[A[i + j] for j in range(3)] for i in range(3)])

x, y, q = s.symbols("x y q")
D = s.Poly(hankel(row_polynomials(x, y, q)).det(), x, y, q, domain=s.ZZ)
print("D =", s.collect(D.as_expr(), q, func=s.factor))
print("[x^2 y^0 q^4] D =", D.coeff_monomial((2, 0, 4)))

A = row_polynomials(1, 0, 4)
print("A_0 through A_4 =", A)
print("integer determinant =", hankel(A).det())
```
