import json

m = 1_000_000

def square_sum(n):
    return n * (n - 1) * (2 * n - 1) // 6

s = [square_sum(j * m) for j in range(5)]
u, v, w = (s[j + 2] - 2 * s[j + 1] + s[j] for j in range(3))
value = u * w - v * v
assert value == -4 * m**6

print(json.dumps({
    "violates": value < 0,
    "parameters": f"m={m}",
    "value": str(value),
    "construction": (
        "JS[0,0]=1, zero outside 0<=k<=n; for n>=1, "
        "JS[n,k]=JS[n-1,k-1]+(x*k*k+y*k)*JS[n-1,k]. "
        "A[n]=sum(JS[n,k]*q^k for 0<=k<=n); H[i,j]=A[i+j]. "
        f"Take rows and columns (0,{m},{2*m}) in that order. "
        f"Extract the coefficient of x^2*y^0*q^{6*m-2} in the determinant."
    )
}))
