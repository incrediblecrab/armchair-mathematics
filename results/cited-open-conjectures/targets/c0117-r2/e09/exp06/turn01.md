```python
from math import comb, factorial
from collections import Counter

N = 180
S = 2*N - 1
fac = [factorial(s) for s in range(S+1)]
sq, rhs = [], []
for s in range(S):
    c = [comb(s, i) for i in range(s+1)]
    sq.append([v*v for v in c])
    rhs.append([v*(v - (c[i-1] if i else 0)) for i, v in enumerate(c)])

# U_k[s] = (s!)^2 [z^s] F_k. The Gessel/Toda recurrence loses
# one known coefficient per width, hence the initial precision 359.
prev = [1] + [0]*S
cur = [1]*(S+1)
p = [[0]*(N+1) for _ in range(N+1)]
for s in range(1, N+1):
    p[s][1] = 1
for k in range(1, N):
    nxt = fac[:k+2]  # U_{k+1}[s] = s! for s <= k+1
    for s in range(k+2, len(cur)-1):
        R = sum(w*cur[i]*cur[s+1-i] for i, w in enumerate(rhs[s]))
        L = sum(sq[s][i]*v*prev[s-i] for i, v in enumerate(nxt))
        nxt.append(R-L)  # coefficient multiplying nxt[s] on the left is 1
    for s in range(k+1, N+1):
        p[s][k+1] = nxt[s] - cur[s]
    prev, cur = cur, nxt

assert p[6][1:7] == [1, 131, 381, 181, 25, 1]
for s in range(1, N+1):
    assert sum(p[s]) == fac[s] and all(x > 0 for x in p[s][1:s+1])
    if s >= 2:
        assert p[s][2] == comb(2*s, s)//(s+1)-1
        assert p[s][s-1] == (s-1)**2

b = [row[:s+1][::-1] + [0]*(N-s) for s, row in enumerate(p)]
sign = lambda x: (x > 0) - (x < 0)
total, central = Counter(), Counter()
best, worst_loss = None, None
by_t = []
for t in range(65, 89):
    local = None
    r = 2*t
    for a in range(1, 9):
        for g in range(5):
            m, n = r-a, r-1+g
            d = m+n-r
            key = (t, a, g, m, n, d)
            A = sum(b[m-1][j]*b[n+1][r-j] for j in range(r+1))
            B = sum(b[m][j]*b[n][r-j] for j in range(r+1))
            D = A-B
            C = b[m-1][t]*b[n+1][t] - b[m][t]*b[n][t]
            assert B > 0
            total[sign(D)] += 1
            central[sign(C)] += 1
            if D < 0:
                print("COUNTEREXAMPLE (t,a,g,m,n,d), A, B:", key, A, B)
            if local is None or D*local[1] < local[0]*B:
                local = (D, B, key)
            if best is None or D*best[1] < best[0]*B:
                best = (D, B, key)
            if a == 1:
                loss = (comb(2*t-2, t-1)//t)**2 * b[n+1][t]
                if worst_loss is None or D*worst_loss[1] < worst_loss[0]*loss:
                    worst_loss = (D, loss, key)
    by_t.append(local)

print("sign counts (-,0,+): full", [total[i] for i in (-1,0,1)],
      "central split", [central[i] for i in (-1,0,1)])
D, B, key = best
print("minimum D/B: (t,a,g,m,n,d), floor(10^9 D/B)", key, 10**9*D//B)
print("minimizers (a,g) by t:", Counter(v[2][1:3] for v in by_t))
print("per-t minima strictly decreasing:",
      all(v[0]*w[1] > w[0]*v[1] for v,w in zip(by_t,by_t[1:])))
print("floor(10^9 min D/B) at t=65,76,88:",
      [10**9*by_t[i][0]//by_t[i][1] for i in (0,11,23)])
D, loss, key = worst_loss
print("smallest full surplus / central Catalan loss at a=1:",
      key, "floor(log10(D/loss))" if D > 0 else "sign(D)",
      (lambda e: e - (D*10**max(-e,0) < loss*10**max(e,0)))(
          len(str(D))-len(str(loss))) if D > 0 else sign(D))
```
