import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    prev = row + [0]
    row = [0] + [
        prev[k - 1] + k * (k * x + y) * prev[k]
        for k in range(1, n + 1)
    ]
    A.append(sum(c * q**k for k, c in enumerate(row)))

H = Matrix([[A[i + j] for j in range(3)] for i in range(3)])
D = Poly(H.det(), x, y, q)
coefficient = int(D.coeff_monomial(x**2 * q**4))
N = 4
value = int(D.as_expr().subs({x: 1, y: 0, q: N}))

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=N={N}",
    "value": str(value),
    "construction": (
        "JS[0,0]=1, zero outside 0<=k<=n; for n>=1 use "
        "JS[n,k]=JS[n-1,k-1]+(x*k*k+y*k)*JS[n-1,k]. "
        "A[n]=sum_k JS[n,k]*q^k. Take det(A[i+j]) with rows and "
        "columns (0,1,2). Before specialization its coefficient "
        f"of x^2*y^0*q^4 is {coefficient}."
    )
}))
