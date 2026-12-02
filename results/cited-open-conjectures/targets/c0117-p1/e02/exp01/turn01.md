```python
from math import comb, factorial
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
N, K = 256, 513
fac = [factorial(s) for s in range(K + 1)]
B, W = [], []
pascal = [1]
for s in range(K + 1):
    B.append([v*v for v in pascal])
    W.append([(pascal[i] - (pascal[i-1] if i else 0))**2
              for i in range(s//2 + 1)])
    pascal = [1] + [a+b for a, b in zip(pascal, pascal[1:])] + [1]

def make_rows():
    P = [[0] * (s+1) for s in range(N+2)]
    prev, cur = [1] + [0]*K, [1]*(K+1)
    for s in range(1, N+2):
        P[s][1] = 1

    # cur[s] = (s!)^2 [z^s] T_k. Pairing i,j with i+j=s+1
    # on the differentiated side gives weight
    # ((j-i)*binom(s+1,i)/(s+1))^2 = W[s][i] for i<j.
    for k in range(1, N+1):
        last = len(cur)-2
        nxt = fac[:k+2]  # LIS <= k+1 automatically for s <= k+1
        for s in range(k+2, last+1):
            t = s+1
            rhs = sum(w * cur[i] * cur[t-i] for i, w in enumerate(W[s]))
            b = B[s]
            lhs_known = sum(b[i] * prev[i] * nxt[s-i] for i in range(1, t))
            nxt.append(rhs - lhs_known)
        assert len(nxt) == last+1
        for s in range(k+1, N+2):
            P[s][k+1] = nxt[s] - cur[s]
        prev, cur = cur, nxt
        if k % 64 == 0:
            print("generated T", k+1, "through degree", last,
                  "elapsed", round(monotonic()-start, 1), flush=True)
    for s in range(2, N+2):
        assert min(P[s][1:]) > 0 and sum(P[s]) == fac[s]
        assert P[s][s] == 1 and P[s][s-1] == (s-1)**2
        assert P[s][2] == comb(2*s, s)//(s+1) - 1
    return [np.array(row, dtype=object) for row in P]

P = make_rows()
def product(a, b):
    return np.convolve(P[a], P[b])

check = product(2, 5)[4], product(3, 4)[4]
assert check == (102, 62)
print("D(3,4,4):", *check, "difference", check[0]-check[1], flush=True)

best = None
ties = []
counts = [0, 0, 0]  # negative, zero, positive
pairs = 0
for n in range(2, N+1):
    for m in range(max(2, n-1), n+1):
        L, R = product(m-1, n+1), product(m, n)
        assert sum(L) == fac[m-1]*fac[n+1] and sum(R) == fac[m]*fac[n]
        pairs += 1
        interior = None
        for d in range(3, m+n):
            a, b = L[d], R[d]
            assert b > 0
            counts[1 + (a > b) - (a < b)] += 1
            if a < b and counts[0] == 1:
                print("FIRST NEGATIVE", (m,n,d), "L", a, "R", b, flush=True)
            cmp = -1 if best is None else a*best[1] - b*best[0]
            if cmp < 0:
                best, ties = (a,b), [(m,n,d)]
            elif cmp == 0:
                ties.append((m,n,d))
            if n in (32,64,128,256) and 2*min(d,m+n-d) >= n:
                if interior is None or a*interior[1] < b*interior[0]:
                    interior = (a,b,d)
        if interior is not None:
            a,b,d = interior
            print("both degree and deficit >= n/2:", (m,n,d),
                  "floor(10^12*(L/R-1))", 10**12*(a-b)//b)
assert pairs == 509 and sum(counts) == 129795
print("pairs", pairs, "negative/zero/positive", counts)
print("minimum L/R", Fraction(*best), "at", ties)
print("minimum raw L, R", *best)
```
