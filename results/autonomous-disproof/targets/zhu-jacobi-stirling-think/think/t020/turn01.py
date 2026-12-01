import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    stay = [k * (x * k + y) * v for k, v in enumerate(row)]
    row = [a + b for a, b in zip([0] + row, stay + [0])]
    A.append(sum(v * q**k for k, v in enumerate(row)))

D = Poly(Matrix([[A[i + j] for j in range(3)] for i in range(3)]).det(),
         x, y, q)
coefficient = int(D.coeff_monomial((2, 0, 4)))
t = 4
value = int(D.as_expr().subs({x: 1, y: 0, q: t}))

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}",
    "value": str(value),
    "construction": (
        "JS[0,0]=1, zero outside the triangle; "
        "JS[n,k]=JS[n-1,k-1]+k*(x*k+y)*JS[n-1,k]. "
        "A[n]=sum_k JS[n,k]*q^k. "
        "D=det(A[i+j]) with rows and columns (0,1,2) in increasing order. "
        f"Before specialization, [x^2 y^0 q^4]D={coefficient}."
    )
}))
