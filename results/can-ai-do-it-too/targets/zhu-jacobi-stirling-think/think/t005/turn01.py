import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    nxt = [0] * (n + 1)
    for k, c in enumerate(row):
        nxt[k] += (x*k*k + y*k) * c
        nxt[k + 1] += c
    row = nxt
    A.append(sum(c * q**k for k, c in enumerate(row)))

H = Matrix([[A[i + j] for j in range(3)] for i in range(3)])
D = Poly(H.det(), x, y, q)
coefficient = int(D.coeff_monomial(x**2 * q**4))
t = 4
value = int(D.as_expr().subs({x: 1, y: 0, q: t}))

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(value),
    "construction": (
        "Take rows and columns (0,1,2) of H[i,j]=A[i+j], where "
        "A[n]=sum_k JS[n,k]*q^k, JS[0,0]=1, entries outside the triangle "
        "are zero, and JS[n,k]=JS[n-1,k-1]+(x*k*k+y*k)*JS[n-1,k]. "
        f"Before specialization, [x^2*y^0*q^4] det(H[0:3,0:3])={coefficient}."
    )
}))
