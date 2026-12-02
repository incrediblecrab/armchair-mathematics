```python
from functools import cache
from sympy import QQ
from sympy.polys.rings import ring

R, u, v = ring("u,v", QQ)
q, n = u + 2, v + 4
zero, one = R.zero, R.one

@cache
def gaussian(m, k):
    if k == 0 or k == m:
        return one
    return gaussian(m-1, k-1) + q**k * gaussian(m-1, k)

types = [(r-j, j) for r in range(6) for j in range(min(r, 3)+1)] + [None]
ranks = [sum(t) if t is not None else 6 for t in types]
N = len(types)
Z = [[zero for _ in types] for _ in types]
for s, a in enumerate(types):
    Z[s][-1] = one
    if a is None:
        continue
    i, j = a
    for t, (k, l) in enumerate(types[:-1]):
        if k < i or l < j:
            continue
        b = one
        if l < 3:
            for h in range(l-j):
                b = (b * (n-j-h)).quo_ground(QQ(h+1))
        Z[s][t] = gaussian(6-i, k-i) * b

# Matrices aggregate incidence entries over all upper flats of each type
# for one fixed lower flat. Convolution is ordinary matrix multiplication.
M = [[zero for _ in types] for _ in types]
for s in range(N):
    M[s][s] = one
    for t in range(s+1, N):
        M[s][t] = -sum((M[s][w]*Z[w][t] for w in range(s, t)), zero)

H = [[zero for _ in range(6)] for _ in types]
H[-1][0] = one
for s in reversed(range(N-1)):
    for t in range(s+1, N):
        if not Z[s][t]:
            continue
        d = ranks[t] - ranks[s]
        # chi^rev = mu^rev * zeta; twist by (-1)^d.
        K = [zero for _ in range(d+1)]
        for w in range(s, t+1):
            if M[s][w] and Z[w][t]:
                e = ranks[w]-ranks[s]
                K[e] = K[e] + (-1)**d * M[s][w]*Z[w][t]
        assert not sum(K, zero)
        # Off-diagonal K/(x-1); then triangular back substitution for H*.
        b = zero
        for e in range(d):
            b = b - K[e]
            for f in range(6-e):
                H[s][e+f] = H[s][e+f] + b*H[t][f]

h = H[0]
assert h == h[::-1]
A, B, C = h[0], h[1]-5*h[0], h[2]-3*h[1]+5*h[0]
D = B**2 - 4*A*C
print("variables: u=q-2, v=n-4; number of types:", N)
for name, P in zip(("A", "B", "C", "D"), (A, B, C, D)):
    print(name, "at (2,4):", str(P.get((0,0), 0)))
    for j in range(1+max(j for i,j in P)):
        row = sorted((i,c) for (i,k),c in P.items() if k == j)
        print(" v^%d: u-degree %d, nonzero %d, minimum %s, negatives %s" %
              (j, row[-1][0], len(row), min(c for _,c in row),
               [(i,str(c)) for i,c in row if c < 0]))
print("H* ascending at (2,4):", [str(p.get((0,0), 0)) for p in h])
print("D(2,4+v) ascending:", [str(D.get((0,j), 0)) for j in range(5)])
```
