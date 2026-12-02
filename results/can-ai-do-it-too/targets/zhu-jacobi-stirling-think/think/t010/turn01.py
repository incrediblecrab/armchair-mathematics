import json
from sympy import Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    prev = row + [0]
    row = [
        (prev[k - 1] if k else 0) + k * (k*x + y) * prev[k]
        for k in range(n + 1)
    ]
    A.append(sum(a * q**k for k, a in enumerate(row)))

V = A[2] - A[1]**2
C = A[3] - A[1]*A[2]
W = A[4] - A[2]**2
det = Poly(V*W - C**2, x, y, q)

t = 4
value = int(det.as_expr().subs({x: 1, y: 0, q: t}))
coeff = int(det.coeff_monomial(x**2 * q**4))
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}; rows=columns=(0,1,2)",
    "value": str(value),
    "construction": (
        "Set JS[0,0]=1 and JS[n,k]=0 outside 0<=k<=n. For n>=1 use "
        "JS[n,k]=JS[n-1,k-1]+(x*k^2+y*k)*JS[n-1,k]. "
        "Set A[n]=sum_k JS[n,k]*q^k. Take det(A[i+j]) for i,j=0,1,2. "
        f"Before specialization its x^2*y^0*q^4 coefficient is {coeff}."
    )
}))
