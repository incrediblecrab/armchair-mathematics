import json
from math import comb

t = 4
row = [1]
a = [1]
for _ in range(4):
    nxt = [0] * (len(row) + 1)
    for k, c in enumerate(row):
        nxt[k] += k * k * c
        nxt[k + 1] += c
    row = nxt
    a.append(sum(c * t**k for k, c in enumerate(row)))

def centered(r):
    return sum(comb(r, j) * (-a[1])**(r - j) * a[j] for j in range(r + 1))

# The unitriangular basis change from 1,z,z^2 to 1,z-t,(z-t)^2
# preserves the Hankel determinant and makes the first centered moment zero.
v, c, f = map(centered, (2, 3, 4))
value = v * (f - v*v) - c*c

print(json.dumps({
    "violates": value < 0,
    "parameters": f"x=1, y=0, q=t={t}",
    "value": str(value),
    "construction": "JS[0,0]=1, zero outside the triangle; "
                    "JS[n,k]=JS[n-1,k-1]+k^2*JS[n-1,k]. "
                    "A[n]=sum_k JS[n,k]*t^k, with no factorial weight. "
                    "Take det(A[i+j]) with rows and columns both (0,1,2)."
}))
