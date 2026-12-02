```python
from fractions import Fraction as F
from math import prod

def sweep(N):
    # B = (1 + u/3)/A, computed by exact series division.
    a, b = [F(1)], [F(1)]
    for j in range(1, N + 1):
        a.append(a[-1] * F(2**(j-1), 2**j - (-1)**j))
        b.append(F(j == 1, 3) - sum(a[i] * b[j-i] for i in range(1, j+1)))

    # P = B(u) B(tu) B(t^2 u), with t^3 = 1.
    P = [[F(0)] * 3 for _ in range(N + 1)]
    P[0][0] = F(1)
    for e in range(3):
        Q = [[F(0)] * 3 for _ in range(N + 1)]
        for k, row in enumerate(P):
            for r, x in enumerate(row):
                if x:
                    for j in range(N - k + 1):
                        Q[k+j][(r + e*j) % 3] += x * b[j]
        P = Q

    # Multiplication by T: each lower-degree row contributes its sum
    # to 3[u^n t^0]TP, while the degree-n row contributes 3P[n][0].
    delta, prefix = {}, F(0)
    for n, row in enumerate(P):
        if n and n % 3 == 0:
            delta[n] = prefix + 3 * row[0]
        prefix += sum(row)
    return delta, P

check, _ = sweep(6)
assert check[6] == F(4453, 10395)
print("Calibration: n=6", check[6], flush=True)

D, P = sweep(60)
ranks = range(6, 61, 3)
for n in ranks:
    order = 2**(n*(n-1)//2) * prod(2**j - (-1)**j for j in range(1, n+1)) // 9
    assert (order * D[n]).denominator == 1
    if n <= 15 or D[n] < F(89, 325):
        print("n, delta, 325a-89b:", n, D[n], 325*D[n].numerator - 89*D[n].denominator)
m = min(ranks, key=D.get)
print("Sweep minimum:", m, D[m])
print("Violating ranks:", [n for n in ranks if D[n] < F(89, 325)])
print("floor(10^12 delta), n=18,30,60:", [10**12 * D[n] // 1 for n in (18, 30, 60)])

# Uniform tail certificate beyond the finite sweep:
# A(-u/2)=(1-u/2)A(u), so for C=1/A the coefficient ratios have
# magnitude 1/(2^j-(-1)^j) <= 1/3. Hence sum_j 2^j |C_j| <= 3,
# and sum_j 2^j |B_j| <= (1+2/3)*3 = 5. For P the cubed bound is 125.
# For n>=18, delta[n] differs from the prefix through degree 17 by
# at most 3 * sum_{k>=18,r} |P[k][r]| <= 375/2^18.
S = sum(sum(row) for row in P[:18])
err = F(375, 2**18)
print("Exact prefix through degree 17:", S)
print("Uniform lower bound for n>=18:", S - err)
print("Prefix > 43/100:", S > F(43, 100))
print("43/100 - tail bound > sweep minimum:", F(43, 100) - err > D[m])
```
