import json


def leading_minor(t):
    row = [1]
    moments = [1]
    for n in range(1, 5):
        nxt = [0] * (n + 1)
        for k, v in enumerate(row):
            nxt[k] += k * k * v
            nxt[k + 1] += v
        row = nxt
        moments.append(sum(v * t**k for k, v in enumerate(row)))

    a, b, c, d, e = moments
    return a * (c * e - d * d) - b * (b * e - c * d) + c * (b * d - c * c)


t = 4
value = leading_minor(t)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(value),
    "construction": (
        "Rows and columns (0,1,2) of H[i,j]=A[i+j], where "
        "A[n]=sum_k JS[n,k]*q^k, JS[0,0]=1, and "
        "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k] with out-of-range entries zero."
    )
}))
