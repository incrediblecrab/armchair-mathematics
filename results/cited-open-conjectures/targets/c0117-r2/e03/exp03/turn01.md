```python
from math import comb, factorial
from fractions import Fraction
from itertools import groupby

N = 170
L = 2*N - 1
fac = [factorial(t) for t in range(L+1)]
sq, delta = [], []
for t in range(L+1):
    c = [comb(t, i) for i in range(t+1)]
    sq.append([v*v for v in c])
    delta.append([(c[i] - c[i-1])**2 for i in range(1, t//2+1)])

# U_k(t) = (t!)^2 [z^t] F_k. Each Toda step consumes one degree
# of precision. Pair indices i and t+1-i on its right-hand side.
P = [[0]*(s+1) for s in range(N+1)]
P[0][0] = 1
prev, cur = [1] + [0]*L, [1]*(L+1)
for s in range(1, N+1):
    P[s][1] = 1
for k in range(1, N):
    nxt = fac[:k+2]  # U_{k+1}(t) = t! for t <= k+1
    for t in range(k+2, len(cur)-1):
        rhs = cur[t+1] + sum(w*cur[i]*cur[t+1-i]
                             for i, w in enumerate(delta[t], 1))
        nxt.append(rhs - sum(sq[t][i]*prev[i]*nxt[t-i]
                             for i in range(1, t+1)))
    for s in range(k+1, N+1):
        P[s][k+1] = nxt[s] - cur[s]
    prev, cur = cur, nxt

assert P[7] == [0, 1, 428, 2332, 1821, 421, 36, 1]
for s in range(2, N+1):
    assert sum(P[s]) == fac[s] and min(P[s][1:]) > 0
    assert P[s][2] == comb(2*s, s)//(s+1) - 1
    assert P[s][s-1:] == [(s-1)**2, 1]

def coefficient(a, b, d):
    return sum(P[a][i]*P[b][d-i]
               for i in range(max(1, d-b), min(a, d-1)+1))

def sign(v):
    return (v > 0) - (v < 0)

global_best = None
total = [0, 0, 0]  # negative, zero, positive
for m in range(7, 14):
    n = m*m
    signs = [(j, sign(P[n][j] - (m-1)**2 *
                      (P[n][j+1] if j < n else 0))) for j in range(1, n+1)]
    runs = []
    for value, group in groupby(signs, key=lambda pair: pair[1]):
        js = [j for j, _ in group]
        runs.append((js[0], js[-1], value))
    print("m,n =", m, n, "endpoint sign runs (first j,last j,sign):", runs)

    data = {}
    counts = [0, 0, 0]
    for d in range(m+1, n+2):
        A = coefficient(m-1, n+1, d)
        B = coefficient(m, n, d)
        data[d] = Fraction(A, B)
        counts[sign(A-B)+1] += 1
    total = [x+y for x, y in zip(total, counts)]
    best = min(data.values())
    ds = [d for d in data if data[d] == best]
    candidate = (best, m, n, ds[0])
    global_best = candidate if global_best is None else min(global_best, candidate)
    steps = [sign(data[d+1]-data[d]) for d in range(m+1, n+1)]
    print("  D counts (-,0,+):", counts, "minimum A/B:", best, "degrees:", ds)
    print("  consecutive ratio steps (down,equal,up):",
          [steps.count(v) for v in (-1, 0, 1)])
    cross_ds = sorted({m+j for run in runs[1:] for j in (run[0]-1, run[0])})
    print("  crossover degrees and floor(1000*A/B):",
          [(d, (1000*data[d])//1) for d in cross_ds if d in data])
    if counts[0]:
        d = ds[0]
        print("  counterexample A,B,D:", coefficient(m-1, n+1, d),
              coefficient(m, n, d), coefficient(m-1, n+1, d)-coefficient(m, n, d))
print("total D counts (-,0,+):", total)
print("global minimum (A/B,m,n,d):", str(global_best[0]), global_best[1:])
```
