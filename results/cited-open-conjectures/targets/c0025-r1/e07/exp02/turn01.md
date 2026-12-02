```python
from fractions import Fraction as F
from itertools import product
from math import gcd

N = 24
target = F(89, 325)
rows = []

for q in (3, 4, 5, 7, 8, 9, 13, 16):
    m = q - 1
    D = [1]
    for k in range(1, N + 1):
        D.append(D[-1] * (q**k - 1))

    # T[K][d] is scaled by D[K]; d is a generator exponent modulo q-1.
    weight = [[(-1)**k * (D[i+k] // (D[i] * D[k]))
               for k in range(N-i+1)] for i in range(N+1)]
    T = [[0] * m for _ in range(N+1)]
    T[0][0] = 1
    for s in range(m):
        U = [[0] * m for _ in range(N+1)]
        for i, row in enumerate(T):
            for d, v in enumerate(row):
                if v:
                    for k, w in enumerate(weight[i]):
                        U[i+k][(d+s*k) % m] += v*w
        T = U

    lower = F(0)
    for n, row in enumerate(T):
        gl_top = F(sum(row), D[n])
        sl_top = F(m * row[0], D[n])
        if n >= 3:
            delta = lower + sl_top
            correction = sl_top - gl_top
            order = q**(n*(n-1)//2) * D[n] // (m*gcd(n, m))
            assert 0 < delta < 1 and (delta*order).denominator == 1
            if gcd(n, m) == 1:
                assert correction == 0
            if n == 3:
                torus = q*q + q + 1
                assert delta == F(torus-gcd(3, m), 3*torus)
            rows.append((delta, n, q, lower, sl_top, gl_top, correction))
        lower += gl_top

    best = min(r for r in rows if r[2] == q)
    print(f"q={q}: minimum {best[0]} at n={best[1]}")

best = min(rows)
print("cases:", len(rows), "below threshold:", sum(r[0] < target for r in rows))
print("global minimizers (n,q):", [(r[1], r[2]) for r in rows if r[0] == best[0]])
print("minimum and gap:", best[0], best[0]-target)
print("at minimum: K<n sum, SL top, GL top, SL-GL:", *best[3:])
print("minimum for n>=4 (delta,n,q):", *min(r for r in rows if r[1] >= 4)[:3])
print("largest determinant loss (SL-GL,n,q):", min((r[6], r[1], r[2]) for r in rows))

# Independent count at (3,4), with F4 = F2[x]/(x^2+x+1), x encoded as 2.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
def det(a,b,c,d,e,f,g,h,i):
    return (M[a][M[e][i] ^ M[f][h]] ^ M[b][M[d][i] ^ M[f][g]]
            ^ M[c][M[d][h] ^ M[e][g]])

total = missed = 0
for a,b,c,d,e,f,g,h,i in product(range(4), repeat=9):
    if det(a,b,c,d,e,f,g,h,i) == 1:
        total += 1
        missed += all(det(a^s,b,c,d,e^s,f,g,h,i^s) for s in (1,2,3))
assert F(missed, total) == next(r[0] for r in rows if r[1:3] == (3,4))
print("direct count (derangements,order): SL", (missed,total),
      "PSL", (missed//3,total//3))
```
