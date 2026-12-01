import json


def leading_minor(N):
    row = [1]
    moments = [1]
    for _ in range(4):
        nxt = [0] * (len(row) + 1)
        for k, c in enumerate(row):
            nxt[k] += k * k * c
            nxt[k + 1] += c
        row = nxt
        moments.append(sum(c * N**k for k, c in enumerate(row)))

    a, b, c, d, e = moments
    return a * (c*e - d*d) - b * (b*e - c*d) + c * (b*d - c*c)


N = 4
value = leading_minor(N)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=N={N}",
    "value": str(value),
    "construction": (
        "Start with JS[0,0]=1 and out-of-range entries zero. Use "
        "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k]. Set "
        "A[n]=sum_{k=0}^n JS[n,k]*N^k, without factorial weights. "
        "Take det([A[i+j]]) with rows and columns both indexed by (0,1,2)."
    ),
}))
