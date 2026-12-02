import json

def leading_minor(t):
    row = [1]
    moments = [1]
    for _ in range(4):
        nxt = [0] * (len(row) + 1)
        for k, weight in enumerate(row):  # weight = JS[n,k] * t**k
            nxt[k] += k * k * weight
            nxt[k + 1] += t * weight
        row = nxt
        moments.append(sum(row))

    a, b, c, d, e = moments
    return a * (c * e - d * d) - b * (b * e - c * d) + c * (b * d - c * c)

t = 4
value = leading_minor(t)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}",
    "value": str(value),
    "construction": "JS[0,0]=1, zero outside the triangle; "
                    "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k] for n>=1. "
                    "A[n]=sum_k JS[n,k]*t^k. Take det([A[i+j]]), "
                    "with rows and columns both indexed by (0,1,2)."
}))
