import json
from sympy import Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    prev = row + [0]
    row = [0] + [
        prev[k - 1] + (x*k*k + y*k)*prev[k]
        for k in range(1, n + 1)
    ]
    A.append(sum(c * q**k for k, c in enumerate(row)))

# Eliminate the first column below the pivot A[0] = 1.
det = Poly(
    (A[2] - A[1]**2) * (A[4] - A[2]**2)
    - (A[3] - A[1]*A[2])**2,
    x, y, q,
)

N = 4
value = int(det.as_expr().subs({x: 1, y: 0, q: N}))
coeff = int(det.coeff_monomial(x**2 * q**4))
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=N={N}",
    "value": str(value),
    "construction": (
        "Start with JS[0,0]=1 and zero outside the triangle. "
        "Set JS[n,k]=JS[n-1,k-1]+(x*k*k+y*k)*JS[n-1,k]. "
        "Use A[n]=sum_k JS[n,k]*q^k without factorial weights. "
        "Take det([A[i+j]]) with rows and columns both (0,1,2). "
        f"Before specialization its x^2*y^0*q^4 coefficient is {coeff}."
    ),
}))
