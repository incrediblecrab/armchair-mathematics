import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]

for n in range(1, 5):
    previous_k_minus_1 = [0] + row
    previous_k = row + [0]
    row = [
        previous_k_minus_1[k] + (x*k*k + y*k)*previous_k[k]
        for k in range(n + 1)
    ]
    A.append(sum(a * q**k for k, a in enumerate(row)))

H = Matrix([[A[i + j] for j in range(3)] for i in range(3)])
minor = Poly(H.det(), x, y, q)
coefficient = minor.coeff_monomial((2, 0, 4))
t = 4
value = int(minor.as_expr().subs({x: 1, y: 0, q: t}))

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}",
    "value": str(value),
    "construction": (
        "JS[0,0]=1, zero outside 0<=k<=n; "
        "JS[n,k]=JS[n-1,k-1]+(x*k^2+y*k)*JS[n-1,k] for n>=1. "
        "A[n]=sum_k JS[n,k]*q^k without factorial weights. "
        "Take det(A[i+j]) with rows and columns both (0,1,2). "
        f"Before specialization its x^2*y^0*q^4 coefficient is {coefficient}."
    )
}))
