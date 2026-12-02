import json


def moments(t):
    row = [1]  # Entry k is JS[n,k] * t**k at x=1, y=0.
    a = [1]
    for _ in range(4):
        nxt = [0] * (len(row) + 1)
        for k, v in enumerate(row):
            nxt[k] += k * k * v
            nxt[k + 1] += t * v
        row = nxt
        a.append(sum(row))
    return a


t = 4
a, b, c, d, e = moments(t)
value = a * (c * e - d * d) - b * (b * e - c * d) + c * (b * d - c * c)

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(value),
    "construction": (
        "Start with JS[0,0]=1 and zero outside the triangle. Set "
        "JS[n,k]=JS[n-1,k-1]+k*k*JS[n-1,k] and A[n]=sum_k JS[n,k]*q**k. "
        "Take the determinant of (A[i+j]) with rows and columns both (0,1,2)."
    )
}))
