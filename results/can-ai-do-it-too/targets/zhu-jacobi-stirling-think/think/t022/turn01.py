import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
moments = [1]

for n in range(1, 5):
    nxt = [0] * (n + 1)
    for k, a in enumerate(row):
        nxt[k + 1] += a
        nxt[k] += k * (k * x + y) * a
    row = nxt
    moments.append(sum(a * q**k for k, a in enumerate(row)))

minor = Poly(Matrix(3, 3, lambda i, j: moments[i + j]).det(), x, y, q)
coefficient = int(minor.coeff_monomial(x**2 * q**4))
t = 4
value = int(minor.as_expr().subs({x: 1, y: 0, q: t}))

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(value),
    "construction": (
        "Rows and columns (0,1,2) of H[i,j]=A[i+j], where "
        "A[n]=sum_k JS[n,k]*q^k, JS[0,0]=1, entries outside 0<=k<=n "
        "are zero, and JS[n,k]=JS[n-1,k-1]+k*(k*x+y)*JS[n-1,k]. "
        f"Before specialization, [x^2 y^0 q^4]det(H[0:3,0:3])={coefficient}."
    )
}))
