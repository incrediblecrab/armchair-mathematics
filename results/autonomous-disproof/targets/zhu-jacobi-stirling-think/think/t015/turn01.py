import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    row = [
        left + k * (k*x + y) * same
        for k, (left, same) in enumerate(zip([0] + row, row + [0]))
    ]
    A.append(sum(c * q**k for k, c in enumerate(row)))

D = Poly(Matrix(3, 3, lambda i, j: A[i + j]).det(), x, y, q)
a, b = x + y, 4*x + 2*y
assert D == Poly(q**3 * (a*b*(b-a) - q*(b-2*a)**2), x, y, q)

t = 4
value = int(D.as_expr().subs({x: 1, y: 0, q: t}))
coefficient = int(D.coeff_monomial(x**2 * q**4))
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}",
    "value": str(value),
    "construction": (
        "D=det(A[i+j]) with rows and columns (0,1,2) in increasing order. "
        "A[n]=sum_k JS[n,k]*q^k, JS[0,0]=1, zero outside 0<=k<=n, "
        "JS[n,k]=JS[n-1,k-1]+k*(k*x+y)*JS[n-1,k]. "
        f"Before specialization, [x^2 y^0 q^4]D={coefficient}."
    )
}))
