import json


def moments(t):
    row = [1]
    a = [1]
    for _ in range(4):
        nxt = [0] * (len(row) + 1)
        for k, entry in enumerate(row):
            nxt[k] += k * k * entry
            nxt[k + 1] += entry
        row = nxt
        a.append(sum(entry * t**k for k, entry in enumerate(row)))
    return a


t = 4
a0, a1, a2, a3, a4 = moments(t)
det = (a0 * (a2 * a4 - a3 * a3)
       - a1 * (a1 * a4 - a2 * a3)
       + a2 * (a1 * a3 - a2 * a2))
assert det == 4 * t**3 * (3 - t)

print(json.dumps({
    "violates": det < 0,
    "parameters": f"x=1, y=0, q={t}",
    "value": str(det),
    "construction": (
        "JS[0,0]=1, zero outside 0<=k<=n; for n>=1 use "
        "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k]. "
        "Set A[n]=sum_k JS[n,k]*q^k without factorial weights. "
        "Take det([A[i+j]]) with rows and columns both (0,1,2)."
    )
}))
