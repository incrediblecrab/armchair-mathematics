```python
from fractions import Fraction as F

# Test the stronger necessary inequality K - 2*c*C >= 0 that would
# follow from Re(-log B) >= c. Find the largest c allowed by the samples.
H = [2274888419769035890194551, 2981160921624226535342920,
     3343180999539241954889943, 3595198229116836214994924,
     3793245888906093543389965, 3957966331618541871402939,
     4099398416629402847194705, 4223406322354606912923965]
D, N = 10**24, len(H)
C = [[F(1, 2*i+2*j+3) for j in range(N)] for i in range(N)]
K0 = [[C[i][j]*F(H[i]+H[j], D) for j in range(N)] for i in range(N)]
eps = F(N, D)

def signs(c, shift):
    A = [[K0[i][j] - 2*c*C[i][j] + shift*(i == j)
          for j in range(N)] for i in range(N)]
    out = ""
    for k in range(N):
        p = A[k][k]
        if p <= 0:
            return out + ("-" if p < 0 else "0")
        out += "+"
        for i in range(k+1, N):
            for j in range(k+1, N):
                A[i][j] -= A[i][k]*A[k][j]/p
    return out

# C is positive definite: it is the Gram matrix of the independent
# monomials t^(2i+1), 0 <= i < N, with Lebesgue measure on [0,1].
def classify(c):
    if signs(c, -eps) == "+"*N:
        return 1
    if signs(c, eps).endswith("-"):
        return -1
    return 0

T = 10**10
a,b = 0,4*T
assert classify(F(a,T)) == 1 and classify(F(b,T)) == -1
while b-a > 1:
    m = (a+b)//2
    sign = classify(F(m,T))
    assert sign, ("inconclusive from sample precision", m)
    if sign > 0:
        a = m
    else:
        b = m
print(f"{a}/{T} < maximum admissible c < {b}/{T}")
print("certifying pivot signs:", signs(F(a,T), -eps), signs(F(b,T), eps))
for c in [F(3,10), F(7,10), F(7,5)]:
    print("c =", c, "certified classification:", classify(c))
```
