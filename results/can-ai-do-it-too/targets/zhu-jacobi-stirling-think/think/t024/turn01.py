import json

t = 4
row = [1]
A = [1]
for n in range(1, 5):
    nxt = [0] * (n + 1)
    for k, a in enumerate(row):
        nxt[k] += k * k * a       # x=1, y=0 in (5.10)
        nxt[k + 1] += a
    row = nxt
    A.append(sum(a * t**k for k, a in enumerate(row)))

a, b, c, d, e = A
value = a * (c * e - d*d) - b * (b * e - c*d) + c * (b*d - c*c)
assert value == 4 * t**3 * (3 - t) == -256

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(value),
    "construction": (
        "Rows and columns (0,1,2) of H[i,j]=A[i+j], where "
        "A[n]=sum_k JS[n,k]*q^k without factorial weights. "
        f"At these parameters A[0:5]={A}."
    ),
}))
