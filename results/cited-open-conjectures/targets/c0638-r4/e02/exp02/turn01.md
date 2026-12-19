```python
from math import comb, factorial, isqrt
from fractions import Fraction
from collections import Counter
from itertools import permutations
from bisect import bisect_left

N = 512
strip = {}
for n in range(256, N + 1):
    # For k <= 2 sqrt(n), both squarings preserve the inequalities.
    strip[n] = [k for k in range(1, isqrt(4*n) + 1)
                if n*(4*k + 1)**2 <= (4*n + k*k)**2 <= n*(4*k + 9)**2]

H = max(max(ks) for ks in strip.values()) + 1
M = N + H
C, W = [], []
for n in range(M):
    row = [comb(n, i) for i in range(n + 1)]
    C.append([v*v for v in row])
    W.append([(row[i] - (row[i-1] if i else 0))**2
              for i in range(n//2 + 1)])

# U[h][n] = (n!)^2 [z^n] F_h. With theta = z d/dz, radial Toda gives
# z F_{h-1} F_{h+1} = F_h theta^2 F_h - (theta F_h)^2.
# Pairing terms i and n+1-i on the right gives weight W[n][i].
U = [[1] + [0]*M, [1]*M]
for h in range(2, H + 1):
    old, cur = U[-2:]
    nxt = [1]
    for n in range(1, M - h + 1):
        rhs = sum(w * cur[i] * cur[n+1-i] for i, w in enumerate(W[n]))
        lhs_known = (sum(C[n][i] * old[i] * nxt[n-i] for i in range(1, n+1))
                     if h > 2 else 0)
        nxt.append(rhs - lhs_known)
    U.append(nxt)

assert all(U[2][n] == comb(2*n, n)//(n+1) for n in range(N+1))
for h in range(1, H+1):
    assert U[h][h] == factorial(h) and U[h][h+1] == factorial(h+1)-1
direct = Counter()
for perm in permutations(range(8)):
    tails = []
    for v in perm:
        i = bisect_left(tails, v)
        if i == len(tails):
            tails.append(v)
        else:
            tails[i] = v
    direct[len(tails)] += 1
assert all(U[k][8]-U[k-1][8] == direct[k] for k in range(1, 9))

def floor24(x):
    return 10**24 * x.numerator // x.denominator

stats = Counter()
extrema = {}
def record(key, x, n, k):
    if key not in extrema:
        extrema[key] = [(x,n,k), (x,n,k)]
    else:
        if x < extrema[key][0][0]:
            extrema[key][0] = (x,n,k)
        if x > extrema[key][1][0]:
            extrema[key][1] = (x,n,k)

for n, ks in strip.items():
    ts = []
    for k in ks:
        v, w, x, y = (U[j][n] for j in range(k-2, k+2))
        L, P, R = w-v, x-w, y-x
        assert min(v, L, P, R) > 0
        q = Fraction(w, x)
        marked = 1 <= 3*q <= 2
        ru = Fraction(x*x, w*y)
        rb = Fraction(P, x)**2 / (Fraction(L, w)*Fraction(R, y))
        t = ru*rb
        assert t == Fraction(P*P, L*R)
        ts.append(t)
        stats["pairs"] += 1
        stats["marked"] += marked
        stats["RU > 1"] += ru > 1
        stats["Rb > 1"] += rb > 1
        stats["Rb = 1"] += rb == 1
        stats["T > 1"] += t > 1
        for key, value in (("T",t), ("RU",ru), ("Rb",rb), ("q",q)):
            record(key, value, n, k)
        if marked:
            record("T_marked", t, n, k)
        if t < 1:
            print("COUNTEREXAMPLE n,k,L,P,R,gap:", n,k,L,P,R,P*P-L*R)
    stats["rows with T strictly decreasing in k"] += all(a>b for a,b in zip(ts,ts[1:]))
    if n in (256, 320, 384, 448, 512):
        print("row n,k_min,k_max,floor(1e24*(row_min_T-1)):",
              n, ks[0], ks[-1], floor24(min(ts)-1))

print("counts:", dict(stats))
for key, ends in extrema.items():
    print(key, "min,max as (n,k,floor(1e24*value)):",
          [(n,k,floor24(x)) for x,n,k in ends])
t,n,k = extrema["T"][0]
v,w,x,y = (U[j][n] for j in range(k-2,k+2))
ru = Fraction(x*x,w*y)
print("at minimum: n,k,floors at scale 1e24 for q,RU,Rb,T-1:",
      n,k,*(floor24(a) for a in (Fraction(w,x),ru,t/ru,t-1)))
print("exact minimum T-1:", t-1)
```
