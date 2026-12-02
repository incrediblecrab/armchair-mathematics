```python
from fractions import Fraction as R
from itertools import groupby

def advance(prev, cur, a, b, c, y):
    # T_next = (a*y*T_cur - b*T_prev)/c; entries are T, T', T''.
    v, w, u = cur
    return ((a*y*v - b*prev[0])/c,
            (a*(v + y*w) - b*prev[1])/c,
            (a*(2*w + y*u) - b*prev[2])/c)

neg = {N: [] for N in range(11, 161)}
zeros = []
minimum = {}
shortest = None
for j in range(129):
    y = R(j, 32)
    P = [(R(1), R(0), R(0)), (2*y, R(2), R(0))]
    Q = P.copy()
    for n in range(1, 159):
        P.append(advance(P[-2], P[-1], 2*(2*n+1), n*n, (n+1)**2, y))
        Q.append(advance(Q[-2], Q[-1], 2, n, n+1, y))
        d = n+1
        N = d+1
        if N < 11:
            continue
        half_r = R(N//2, 2)
        f, fp, fpp = (p - half_r*(q + q2)
                      for p, q, q2 in zip(P[d], Q[d], Q[d-2]))
        L = fp*fp - f*fpp
        key = N % 2
        if key not in minimum or L < minimum[key][0]:
            minimum[key] = (L, N, j)
        if L == 0:
            zeros.append((N, j))
        elif L < 0:
            neg[N].append(j)
            size = len(str(L))
            if shortest is None or (size, N, j) < shortest[:3]:
                shortest = (size, N, j, L)

count = sum(map(len, neg.values()))
print("evaluations, positive, zero, negative:",
      150*129, 150*129-len(zeros)-count, len(zeros), count)
if zeros:
    print("first zeros:", zeros[:10])
for parity, (L, N, j) in sorted(minimum.items()):
    print("minimum for N parity", parity, "at (N,j)", (N,j),
          "floor(10^12 * L) =", (10**12 * L).__floor__())
if shortest is not None:
    _, N, j, L = shortest
    print("shortest exact negative certificate: N =", N, "j =", j, "L =", L)
    affected = [N for N, js in neg.items() if js]
    runs = [list(g) for _, g in groupby(affected, key=lambda x, c=iter(affected): 0)] if False else []
    for _, g in groupby(enumerate(affected), lambda t: t[1]-t[0]):
        ns = [N for _, N in g]
        runs.append((ns[0], ns[-1]))
    print("inclusive N ranges with negatives:", runs)
    print("negative j at first affected N =", affected[0], ":", neg[affected[0]])
```
