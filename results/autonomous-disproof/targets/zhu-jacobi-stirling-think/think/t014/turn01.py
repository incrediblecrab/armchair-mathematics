import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for _ in range(4):
    nxt = [0] + row
    for k, c in enumerate(row):
        nxt[k] += k * (x * k + y) * c
    row = nxt
    A.append(sum(c * q**k for k, c in enumerate(row)))

H = Matrix([[A[i + j] for j in range(3)] for i in range(3)])
minor = Poly(H.det(), x, y, q)
coefficient = int(minor.coeff_monomial(x**2 * q**4))
t = 4
value = int(minor.as_expr().subs({x: 1, y: 0, q: t}))

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}; rows=columns=(0,1,2)",
    "value": str(value),
    "construction": (
        "Set JS[0,0]=1 and out-of-triangle entries to zero. For n=1..4 use "
        "JS[n,k]=JS[n-1,k-1]+k*(x*k+y)*JS[n-1,k]. Set A[n]=sum_k JS[n,k]*q^k. "
        "The value is det([A[i+j]] for i,j=0,1,2) at the stated parameters; "
        f"before specialization its x^2*y^0*q^4 coefficient is {coefficient}."
    )
}))
