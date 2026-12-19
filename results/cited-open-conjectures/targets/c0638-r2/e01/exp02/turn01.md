```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter

pairs = [(n, k) for k in range(12, 25) for n in range(51, 257)
         if 4*n > k*k and 4*k**3 <= (4*n-k*k)**2 <= 16*k**3]
J = max(k+1 for n, k in pairs)
D = max(n for n, k in pairs) + J-1
B = [[comb(n, i)**2 for i in range(n+1)] for n in range(D+1)]
fac = [factorial(n) for n in range(D+1)]

# A[j][n] = (n!)^2 [z^n] F_j. Each Toda step uses one extra degree.
# With theta = z*d/dz, z F_{j-1} F_{j+1} = F_j theta^2 F_j - (theta F_j)^2.
A = [[1]+[0]*D, [1]*(D+1)]
for j in range(1, J):
    prev, cur = A[-2:]
    nxt = []
    for n in range(len(cur)-1):
        m = n+1
        # Pair terms at i and m-i; the middle term vanishes.
        v = sum(B[m][i]*(m-2*i)**2*cur[i]*cur[m-i]
                for i in range((m+1)//2))
        product, rem = divmod(v, m*m)
        assert rem == 0
        count = product - sum(B[n][i]*prev[i]*nxt[n-i] for i in range(1, n+1))
        assert cur[n] <= count <= fac[n]
        if n <= j+1:
            assert count == fac[n]
        nxt.append(count)
    A.append(nxt)
assert all(v == comb(2*n, n)//(n+1) for n, v in enumerate(A[2]))

def counts(n, k):
    return tuple(A[j][n] for j in range(k-2, k+2))

rows = []
for n, k in pairs:
    a, b, c, d = counts(n, k)
    l, m, r = b-a, c-b, d-c
    assert min(l, m, r) > 0
    rm, ra = Fraction(m*m, l*r), Fraction(c*c, b*d)
    rows.append((n, k, rm, ra))
    if rm < 1:
        print("COUNTEREXAMPLE n,k:", n, k, "P[k-1:k+2]:", (l, m, r),
              "signed minor:", m*m-l*r, "cumulatives:", (a, b, c, d))

def sgn(x):
    return (x > 0) - (x < 0)

def floor18(x):
    return x.numerator * 10**18 // x.denominator

print("pairs:", len(rows))
print("signs (R_M-1, R_A-1, R_M-R_A):",
      sorted(Counter((sgn(m-1), sgn(a-1), sgn(m-a)) for _, _, m, a in rows).items()))
for title, key in [("min R_M", lambda x: x[2]),
                   ("min R_M/R_A", lambda x: x[2]/x[3]),
                   ("max R_M/R_A", lambda x: -x[2]/x[3])]:
    n, k, m, a = min(rows, key=key)
    print(title, "n,k:", n, k, "floors of 10^18 times (R_M,R_A,R_M/R_A):",
          (floor18(m), floor18(a), floor18(m/a)))
    if title == "min R_M":
        print("exact A[k-2], A[k-1], A[k], A[k+1] at min R_M:", *counts(n, k), sep="\n")
print("k, number tested, n at min R_M, floor(10^6 * min R_M):")
for k in range(12, 25):
    group = [row for row in rows if row[1] == k]
    n, _, m, _ = min(group, key=lambda x: x[2])
    print(k, len(group), n, m.numerator*10**6//m.denominator)
```
