import json


def s(n):
    return n * (n - 1) * (2 * n - 1) // 6


def d(i, j):
    return s(i + j) - s(i) - s(j)


N = 10**6
value = d(1, 1) * d(N, N) - d(1, N)**2

print(json.dumps({
    "violates": value < 0,
    "parameters": f"N={N}",
    "value": str(value),
    "construction": (
        "JS[0,0]=1, with JS[n,k]=0 outside 0<=k<=n. For n>=1, "
        "JS[n,k]=JS[n-1,k-1]+(x*k*k+y*k)*JS[n-1,k]. "
        "Set A[n]=sum_{k=0}^n JS[n,k]*q^k. "
        f"For I=(0,1,{N}), take the coefficient of x^2*y^0*q^{2*N} "
        "in det([A[i+j]] for rows i in I and columns j in I, in that order)."
    ),
}))
