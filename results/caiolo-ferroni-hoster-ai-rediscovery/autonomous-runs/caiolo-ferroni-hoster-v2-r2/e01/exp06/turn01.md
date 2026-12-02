```python
from math import comb

def gamma_columns(r, q):
    # Column j is the coefficient of binom(n,j).
    G = [[0] * (r + 1) for _ in range(r + 1)]
    G[0][0] = 1
    for a in range(1, r + 1):
        for i in range(a + 1):
            G[a][i] = (G[a-1][i-1] if i else 0) + q**i * G[a-1][i]

    # Typed inversion of (F*)^{-1}, Proposition 4.6.
    F = {(0, 0): [1]}
    for k in range(1, r):
        for a in range(k + 1):
            b = k - a
            f = [0] * (k + 1)
            for i in range(a + 1):
                for j in range(b + 1):
                    d = k - i - j
                    if not d:
                        continue
                    w = (-1)**(d + 1) * G[a][i] * comb(b, j)
                    for e, v in enumerate(F[i, j]):
                        for h in range(d + 1):
                            f[e + h] += w * v
            F[a, b] = f

    # In H*=F* (zeta^rev)^sgn, the top term cancels the last
    # monomial of each geometric sum in the inversion for F*_top.
    H = [[0] * r for _ in range(r)]
    for (i, j), f in F.items():
        d = r - i - j
        w = (-1)**(d + 1) * G[r][i]
        for e, v in enumerate(f):
            for h in range(d):
                H[j][e + h] += w * v

    cols = []
    for row in H:
        assert row == row[::-1]
        rem = row.copy()
        col = []
        for k in range((r - 1)//2 + 1):
            c = rem[k]
            col.append(c)
            for h in range(r - 2*k):
                rem[k + h] -= c * comb(r - 1 - 2*k, h)
        assert not any(rem)
        cols.append(col)
    return cols

def evaluate(cols, n):
    return tuple(sum(comb(n, j) * col[k] for j, col in enumerate(cols))
                 for k in range(len(cols[0])))

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

for r in (6, 7):
    m = 2 if r == 6 else 4  # total degree of the discriminant in gamma
    # Each projective flag count has q-degree <= binom(r,2);
    # only binom(n,j) with j<r occur. One extra row/column checks the bounds.
    Q, N = m * comb(r, 2), m * (r - 1)
    grids = {name: [] for name in ("disc", "leading_gamma")}
    good_q = []
    for q in range(2, 2 + Q + 2):
        cols = gamma_columns(r, q)
        gs = [evaluate(cols, n) for n in range(N + 2)]
        if q == 2:
            for n in (0, 1, 2):
                print("sample r,q,n =", (r, q, n), "gamma =", gs[n],
                      "D =", disc(gs[n]))
        nd = newton([disc(g) for g in gs])
        nl = newton([g[-1] for g in gs])
        assert nd[-1] == nl[-1] == 0
        grids["disc"].append(nd[:-1])
        grids["leading_gamma"].append(nl[:-1])
        if min(nd + nl) >= 0 and nd[0] > 0 and nl[0] > 0:
            good_q.append(q)
    print("r =", r, "fixed q certified for EVERY integer n>=0:",
          len(good_q), "of", Q+2, "uncertified:",
          sorted(set(range(2, 2 + Q + 2)) - set(good_q)))
    for name, grid in grids.items():
        coeff = {}
        for j, col in enumerate(zip(*grid)):
            v = newton(list(col))
            assert v[-1] == 0
            coeff.update({(i, j): c for i, c in enumerate(v[:-1]) if c})
        neg = [p for p, c in coeff.items() if c < 0]
        print("r =", r, name, "in binom(q-2,i)*binom(n,j):",
              "bidegrees", tuple(max(p[k] for p in coeff) for k in (0, 1)),
              "nonzero", len(coeff), "negative", len(neg),
              "constant", coeff.get((0, 0), 0),
              "minimum nonzero", min(coeff.values()),
              "first negative indices", neg[:12], flush=True)
```
