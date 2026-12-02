import json
from sympy import Matrix, Poly, symbols

x, y, q = symbols("x y q")
row = [1]
A = [1]
for n in range(1, 5):
    rise = [0] + row
    stay = row + [0]
    row = [rise[k] + (x*k*k + y*k)*stay[k] for k in range(n + 1)]
    A.append(sum(c*q**k for k, c in enumerate(row)))

H = Matrix([[A[i + j] for j in range(3)] for i in range(3)])
D = Poly(H.det(), x, y, q)
assert D.coeff_monomial(x**2 * q**4) == -4

m = 4
value = int(D.as_expr().subs({x: 1, y: 0, q: m}))
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=m={m}",
    "value": str(value),
    "construction": "Set JS[0,0]=1 and out-of-triangle entries to 0. "
                    "For n=1..4 use JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k]. "
                    "Set A[n]=sum_k JS[n,k]*m^k. Take det(A[i+j]) "
                    "with rows and columns both indexed by (0,1,2)."
}))
