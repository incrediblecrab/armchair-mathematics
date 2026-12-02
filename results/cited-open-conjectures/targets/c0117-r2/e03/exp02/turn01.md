```python
from math import comb, factorial, gcd

N, W = 303, 20
L = N + W - 1  # Each Toda step consumes one coefficient of precision.
sq, rhs_weight = [], []
for s in range(L):
    b = [comb(s, i) for i in range(s + 1)]
    sq.append([v*v for v in b])
    rhs_weight.append([v * (v - (b[i-1] if i else 0)) for i, v in enumerate(b)])

# Store (s!)^2 [z^s] F_w as integers. In this basis multiplication
# uses binom(s,i)^2, and F'_w + z F''_w shifts the sequence by one.
prev = [1] + [0]*L
cur = [1]*(L + 1)
P = [None, [cur[s] - prev[s] for s in range(N + 1)]]
for w in range(2, W + 1):
    nxt = []
    for s in range(len(cur) - 1):
        rhs = sum(a * cur[i] * cur[s+1-i] for i, a in enumerate(rhs_weight[s]))
        known = sum(sq[s][i] * prev[i] * nxt[s-i] for i in range(1, s+1))
        nxt.append(rhs - known)  # prev[0] = 1
    if w == 2:
        assert all(v == comb(2*s, s)//(s+1) for s, v in enumerate(nxt))
    P.append([nxt[s] - cur[s] for s in range(N + 1)])
    prev, cur = cur, nxt

assert all(sum(P[w][s] for w in range(1, W+1)) == factorial(s)
           for s in range(1, W+1))
assert all(P[w][s] == 0 if s < w else P[w][s] > 0
           for w in range(1, W+1) for s in range(N+1))

def coeff(s, t, d):
    return sum(P[i][s] * P[d-i][t] for i in range(1, d))

best = None
ties = []
counts = [0, 0, 0]  # negative, zero, positive A-B
for k in range(4, 11):
    d = 2*k + 1
    local = None
    for m in range(k*k, 3*k*k + 1):
        for n in range(m, m+3):
            A, B = coeff(m-1, n+1, d), coeff(m, n, d)
            assert B > 0
            counts[1 + (A > B) - (A < B)] += 1
            if local is None or A*local[1] < local[0]*B:
                local = (A, B, m, n)
            if best is None or A*best[1] < best[0]*B:
                best, ties = (A, B), [(m, n, d)]
            elif A*best[1] == best[0]*B:
                ties.append((m, n, d))
    a, b, m, n = local
    print("k, minimizing (m,n,d), floor(10^12 A/B):", k, (m,n,d), 10**12*a//b)

assert sum(counts) == 2247
a, b = best
g = gcd(a, b)
print("negative, zero, positive:", *counts)
print("global minimizing (m,n,d):", ties)
print("exact reduced numerator:", a//g)
print("exact reduced denominator:", b//g)
```
