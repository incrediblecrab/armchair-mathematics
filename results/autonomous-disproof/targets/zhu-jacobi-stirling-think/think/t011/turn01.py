import json


def leading_minor(q):
    row = [1]
    moments = [1]
    for _ in range(4):
        nxt = [0] * (len(row) + 1)
        for k, entry in enumerate(row):
            nxt[k] += k * k * entry  # (5.10) with x=1, y=0
            nxt[k + 1] += entry
        row = nxt
        moments.append(sum(entry * q**k for k, entry in enumerate(row)))

    a, b, c, d, e = moments
    return a * (c*e - d*d) - b * (b*e - c*d) + c * (b*d - c*c)


q = 4
value = leading_minor(q)
assert value == 4 * q**3 * (3 - q)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={q}",
    "value": str(value),
    "construction": "JS[0,0]=1, zero outside 0<=k<=n; "
                    "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k] for n>=1. "
                    "A[n]=sum_k JS[n,k]*q^k. "
                    "Take det(A[i+j]) with rows and columns both (0,1,2)."
}))
