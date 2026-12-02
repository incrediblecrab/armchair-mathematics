```python
from math import factorial
from sympy import ZZ, primerange
from sympy.polys.rings import ring

# m=h/b. Return 120*b^5 times each gamma coefficient and the point count.
def flag_test(q, h, b):
    C = [[0] * 7 for _ in range(7)]
    C[0][0] = 1
    for n in range(1, 7):
        C[n][0] = 1
        for j in range(1, n + 1):
            C[n][j] = C[n-1][j-1] + q**j * C[n-1][j]
    scale = 120 * b**5
    weights = []
    falling = 1
    for s in range(6):
        weights.append((-1)**s * (120 // factorial(s)) * falling * b**(5-s))
        falling *= h - s*b
    N = [0] + [sum(weights[s] * C[6-s][j] for s in range(7-j))
               for j in range(1, 7)]
    flags = [scale]
    for mask in range(1, 32):
        ranks = [j for j in range(1, 6) if mask & (1 << (j-1))]
        count = N[ranks[0]]
        for i, j in zip(ranks, ranks[1:]):
            count *= C[6-i][j-i]
        flags.append(count)
    beta = flags.copy()
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    G = [0, 0, 0]
    for S in range(16):  # stable omitted ranks in {1,2,3,4}, Theorem 4.9
        if not (S & (S << 1)):
            G[S.bit_count()] += beta[31 ^ S]
    return G, N[1]

def integer_case(q, m):
    g, n = flag_test(q, m, 1)
    assert all(v % 120 == 0 for v in [*g, n])
    a, b, c = (v // 120 for v in g)
    return n // 120, (a, b, c), b*b - 4*a*c

hits = []
tested = 0
for q in primerange(7, 102):
    for m in [*range(3, q), 1, 2]:
        n, g, d = integer_case(q, m)
        tested += 1
        if d < 0:
            hits.append((q, m, n, g, d))
        if (q, m) in {(7, 1), (7, 3), (7, 6), (101, 100)}:
            print("sample q,m,N1,G,Delta:", q, m, n, g, d)
print("finite scan:", tested, "pairs;", len(hits), "negative;", hits[:3])

# Try an exact positivity certificate for the entire parameter region:
# q=7+u, m=(1+(q-1)v)/(1+v), with u,v>=0.
# m=q-1 is the v=infinity endpoint (the leading v coefficient).
R, u, v = ring("u,v", ZZ)
q = 7 + u
(A, B, C), _ = flag_test(q, 1 + (q-1)*v, 1+v)
D = B**2 - 4*A*C
for name, P, vdeg in (("120(1+v)^5 gamma0", A, 5),
                      ("120(1+v)^5 gamma1", B, 5),
                      ("120(1+v)^5 gamma2", C, 5),
                      ("14400(1+v)^10 Delta", D, 10)):
    du = max(i for i, j in P)
    coeffs = [int(P.get((i, j), 0)) for i in range(du+1) for j in range(vdeg+1)]
    print(name, "bidegree", (du, max(j for i, j in P)),
          "coefficient range", (min(coeffs), max(coeffs)),
          "negative/zero", (sum(c < 0 for c in coeffs), coeffs.count(0)),
          "u=0 endpoint coefficients", (int(P.get((0,0), 0)), int(P.get((0,vdeg), 0))))
    if name.startswith("14400"):
        print("minimum coefficient by v degree:",
              [min(int(P.get((i,j), 0)) for i in range(du+1)) for j in range(vdeg+1)])
```
