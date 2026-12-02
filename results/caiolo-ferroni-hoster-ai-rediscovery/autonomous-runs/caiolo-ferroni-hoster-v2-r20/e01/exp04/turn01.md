```python
from math import comb
from fractions import Fraction

def gamma_row(q, ns):
    G = [[1]]
    for k in range(1, 7):
        G.append([1] + [G[k-1][i-1] + q**i * G[k-1][i]
                        for i in range(1, k)] + [1])

    # Props. 4.6-4.7: each proper subflat contributes
    # (-1)^(d+1) * multiplicity * F_sub * (1 + ... + x^s),
    # with s=d for F, s=d-1 for H. Work modulo x^3.
    F = {(0, 0): (1, 0, 0)}
    def subflat_sum(k, l, rank, for_H):
        h0 = h1 = h2 = 0
        for (i, j), (u, v, w) in F.items():
            d = rank - i - j
            if d <= 0 or i > k or j > l:
                continue
            m = (-1)**(d + 1) * G[k][i] * comb(l, j)
            s = d - int(for_H)
            h0 += m*u
            h1 += m*(v + (s >= 1)*u)
            h2 += m*(w + (s >= 1)*v + (s >= 2)*u)
        return h0, h1, h2

    for r in range(1, 6):
        for i in range(r + 1):
            F[i, r-i] = subflat_sum(i, r-i, r, False)
    out = []
    for n in ns:
        u, v, w = subflat_sum(6, n, 6, True)
        a, b, c = u, v - 5*u, w - 3*v + 5*u
        out.append((a, b, c, b*b - 4*a*c))
    return out

def differences(values):
    v = list(values)
    result = []
    while v:
        result.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    return result

# Each chain has q-degree <= binom(6,2) (Gaussian factors along
# a flag of subspaces), and n occurs only as binom(n,j), j<=5.
# Thus deg_(q,n) D <= (30,10). Non-field q are interpolation nodes only.
grid = {q: gamma_row(q, range(16)) for q in range(2, 33)}
for q, n in [(2,0), (2,1), (2,5), (3,1), (16,0), (32,15)]:
    a, b, c, D = grid[q][n]
    print("q,n =", q,n, "gamma =", (a,b,c), "D =", D,
          "D/b^2 =", Fraction(D,b*b))

def certificate(n0):
    by_q = [differences(grid[q][n][3] for n in range(n0,n0+11))
            for q in range(2,33)]
    # C[j][i] multiplies binom(n-n0,j)*binom(q-2,i).
    C = [differences(col) for col in zip(*by_q)]
    for q,n in [(37,22), (64,47), (101,218), (1024,1024**3)]:
        expected = gamma_row(q,[n])[0][3]
        assert expected == sum(x*comb(q-2,i)*comb(n-n0,j)
                               for j,row in enumerate(C)
                               for i,x in enumerate(row))
    neg = [(j,i,x) for j,row in enumerate(C) for i,x in enumerate(row) if x<0]
    print("Newton origin (q,n) =", (2,n0), "constant =", C[0][0],
          "nonzero by n-degree =", [sum(x!=0 for x in row) for row in C],
          "negative count =",len(neg), "first negatives =", neg[:6])
    print("first,last nonzero coefficient at each n-degree:",
          [(r[0],r[-1]) if r else None for row in C
           for r in [[x for x in row if x]]])

certificate(0)
certificate(5)
for n in range(5):
    cs = differences(grid[q][n][3] for q in range(2,33))
    print("fixed n =",n, "D(2,n) =",cs[0], "negative q-differences =",
          [i for i,x in enumerate(cs) if x<0])
```
