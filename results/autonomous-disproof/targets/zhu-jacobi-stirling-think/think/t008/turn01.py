import json


def first_deficit(n):
    # At x=1, y=0, (5.10) gives JS[n,n]=1 and
    # JS[n,n-1]=JS[n-1,n-2]+(n-1)^2, hence this sum of squares.
    return n * (n - 1) * (2 * n - 1) // 6


def schur_linear(i, j):
    return first_deficit(i + j) - first_deficit(i) - first_deficit(j)


N = 10**6
a, b = N, 2 * N
q_degree = 2 * (a + b) - 2

# The normalized Schur entries start at order 1/q, so only their
# linear terms contribute at order 1/q^2 in the determinant.
# By homogeneity, at this q-degree setting x=1,y=0 extracts [x^2 y^0].
value = schur_linear(a, a) * schur_linear(b, b) - schur_linear(a, b) ** 2

print(json.dumps({
    "violates": value < 0,
    "parameters": f"N={N}, a=N, b=2N",
    "value": str(value),
    "construction": (
        "JS[0,0]=1, with zero entries outside 0<=k<=n. For n>=1, "
        "JS[n,k]=JS[n-1,k-1]+(x*k^2+y*k)*JS[n-1,k]. "
        "A[n]=sum_{k=0}^n JS[n,k]*q^k; H[i,j]=A[i+j]. "
        f"I=(0,{a},{b}); value is [x^2 y^0 q^{q_degree}] det(H[I,I])."
    ),
}))
