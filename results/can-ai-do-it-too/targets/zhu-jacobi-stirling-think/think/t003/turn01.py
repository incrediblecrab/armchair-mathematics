import json

t = 4
row = [1]
A = [1]
for n in range(1, 5):
    next_row = [0] * (n + 1)
    for k, count in enumerate(row):
        next_row[k] += k * k * count  # (5.10) at x=1, y=0
        next_row[k + 1] += count
    row = next_row
    A.append(sum(count * t**k for k, count in enumerate(row)))

a, b, c, d, e = A
value = a * (c*e - d*d) - b * (b*e - c*d) + c * (b*d - c*c)
assert value == 4 * t**3 * (3 - t)

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(value),
    "construction": (
        "det[A[i+j]] with rows and columns (0,1,2). "
        "A[n]=sum_k JS[n,k]*q^k, JS[0,0]=1, "
        "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k] at this specialization, "
        f"zero outside 0<=k<=n. A[0:5]={A}."
    ),
}))
