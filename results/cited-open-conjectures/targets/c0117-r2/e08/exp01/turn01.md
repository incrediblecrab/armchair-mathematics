```python
from math import comb, factorial

N = 129
T = 2*N - 1
fac = [factorial(t) for t in range(T+1)]
sq, wt = [], []
for t in range(T+1):
    c = [comb(t, i) for i in range(t+1)]
    sq.append([v*v for v in c])
    wt.append([v*(v - (c[i-1] if i else 0)) for i, v in enumerate(c)])

# Scaled Toda coefficients: a[t] = (t!)^2 [z^t] F_{k-1}.
# One extra size is consumed each time the width increases.
prev = [1] + [0]*T
a = [1]*(T+1)
p = [[0]*(N+2) for _ in range(N+1)]
p[0][0] = 1
for s in range(1, N+1):
    p[s][1] = 1
for k in range(2, N+1):
    b = fac[:k+1]  # Every permutation of size t <= k has width <= k.
    for t in range(k+1, 2*N-k+1):
        w, q = wt[t], sq[t]
        rhs = sum(w[i]*a[i]*a[t+1-i] for i in range(t+1))
        b.append(rhs - sum(q[i]*b[i]*prev[t-i] for i in range(t)))
    for s in range(k, N+1):
        p[s][k] = b[s] - a[s]
    prev, a = a, b

for s in range(1, N+1):
    assert sum(p[s]) == fac[s] and min(p[s][1:s+1]) > 0
    assert p[s][1] == p[s][s] == 1
    if s >= 2:
        assert p[s][2] == comb(2*s, s)//(s+1) - 1
        assert p[s][s-1] == (s-1)**2
assert p[6][1:7] == [1, 131, 381, 181, 25, 1]

e = [[0]*(N+1) for _ in range(N)]
for s in range(1, N):
    for k in range(1, s+1):
        e[s][k] = p[s+1][k] - p[s][k-1]
        assert e[s][k] > 0
    assert e[s][s] == 2*s-1

names = ("size", "width", "odds")
counts = {name: [0, 0, 0] for name in names}  # negative, zero, positive
bad = {name: [] for name in names}
tight = {}
def check(name, s, k, L, R):
    counts[name][1 + (L > R) - (L < R)] += 1
    if L < R:
        bad[name].append((s, k))
    if L > R > 0:
        for key in [(name, "all")] + ([(name, s)] if s in (16, 32, 64, 128) else []):
            old = tight.get(key)
            if old is None or L*old[1] < old[0]*R:
                tight[key] = (L, R, s, k)

for s in range(1, N):
    for k in range(1, s):
        check("width", s, k, e[s][k+1]*p[s][k], e[s][k]*p[s][k+1])
    for k in range(1, s+1):  # k=s includes the zero on the shorter row's right.
        check("odds", s, k, p[s][k]*p[s+1][k+1], p[s][k+1]*p[s+1][k])
    if s > 1:
        for k in range(1, s+1):
            j = min(k, s-1)  # h_{s-1} is extended constantly beyond its support.
            check("size", s, k, e[s][k]*p[s-1][j], e[s-1][j]*p[s][k])

for name in names:
    print(name, "(negative, zero, positive):", counts[name], "first reversals:", bad[name][:12])
    for tag in (16, 32, 64, 128, "all"):
        if (name, tag) in tight:
            L, R, s, k = tight[name, tag]
            print("  tightest strict, finite-ratio check:", tag, "(s,k) =", (s,k),
                  "floor(10^9*(L/R-1)) =", 10**9*(L-R)//R)

open_blocks = [(m,n,min(3*m-5,m+n-33))
               for n in range(11,N) for m in range(11,n+1)
               if min(3*m-5,m+n-33) >= 42]
print("Previously open in block: length pairs, coefficients =",
      len(open_blocks), sum(hi-41 for m,n,hi in open_blocks))
m, n, hi = open_blocks[0]
d = 42
def coeff(a, b, d):
    return sum(p[a][i]*p[b][d-i] for i in range(max(1,d-b),min(a,d-1)+1))
print("First open spot (m,n,d,A,B):", (m,n,d,coeff(m-1,n+1,d),coeff(m,n,d)))
```
