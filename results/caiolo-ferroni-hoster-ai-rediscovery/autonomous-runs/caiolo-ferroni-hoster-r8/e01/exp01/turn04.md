```python
from math import comb

def endpoints(r, q):
    G = [[1]]
    for n in range(1, r):
        a = G[-1]
        G.append([1] + [a[k-1] + q**k*a[k] for k in range(1, n)] + [1])
    upper = [[1]]

    def solve(d, counts):
        p = [0]*d + [(-1)**d]
        for k in range(d):
            scale = (-1)**(d-k+1)*counts[k]
            for j, a in enumerate(upper[k]):
                v = scale*a
                for i in range(j, j+d-k+1):
                    p[i] += v
        assert p.pop() == 0 and p == p[::-1]
        return p

    for d in range(1, r):
        upper.append(solve(d, G[d]))

    def gamma(h):
        row = G[r-2] + [0]
        counts = [1] + [q**(2*k)*row[k] + h*q**(k-1)*row[k-1]
                        for k in range(1, r)]
        p = solve(r, counts)
        g = []
        for j in range((r-1)//2+1):
            a = p[j]
            g.append(a)
            for i in range(r-2*j):
                p[i+j] -= a*comb(r-1-2*j, i)
        assert not any(p)
        return g
    return gamma(2), gamma(q+1)

def bezout_minors(p):
    # Coefficient matrix of (p(z)p'(w)-p(w)p'(z))/(z-w).
    m = len(p)-1
    b = [(i+1)*p[i+1] for i in range(m)] + [0]
    A = [[0]*m for _ in range(m)]
    for i in range(1, m+1):
        for j in range(i):
            v = p[i]*b[j] - b[i]*p[j]
            for k in range(i-j):
                A[i-1-k][j+k] += v
    A = [row[::-1] for row in A[::-1]]
    last = 1
    out = []
    for k in range(m):
        pivot = A[k][k]
        out.append(pivot)
        if k+1 < m:
            assert pivot != 0, ("singular intermediate pivot", p, k)
        for i in range(k+1, m):
            for j in range(i, m):
                v = pivot*A[i][j] - A[i][k]*A[k][j]
                A[i][j] = A[j][i] = v//last
        last = pivot
    return out

def weights(n):
    # n! times the power coefficients of the cardinal Lagrange polynomials.
    rows = []
    for j in range(n+1):
        p = [(-1)**(n-j)*comb(n, j)]
        for t in range(n+1):
            if t != j:
                p = [a-t*b for a,b in zip([0]+p, p+[0])]
        rows.append(p)
    return list(zip(*rows))

def newton_check(vals):
    # f(2+s) = sum_i delta^i f(2) binom(s,i); each basis value
    # is nonnegative for every nonnegative INTEGER s.
    if vals[0] <= 0:
        return False, 0
    for i in range(1, len(vals)):
        vals = [b-a for a,b in zip(vals, vals[1:])]
        if vals[0] < 0:
            return False, i
    return True, None

for r in (9, 10, 11, 12):
    m = (r-1)//2
    C = comb(r, 2)
    # gamma endpoint coefficients have q-degree <= C by induction:
    # each d->k count has degree <= k(d-k), including the pencil row.
    # Minor j thus has degree <= 2j*C in q and <= 2j in u.
    W = {j: weights(2*j) for j in range(1, m+1)}
    cols = {(j,i): [] for j in W for i in range(2*j+1)}
    edges = [[] for _ in range(2*m+2)]
    for s in range(2*m*C+1):
        L, R = endpoints(r, s+2)
        if s == 0:
            base = L[:]
        if s <= C:
            for col, v in zip(edges, L+R):
                col.append(v)
        vals = [bezout_minors([a+u*b for a,b in zip(L,R)])
                for u in range(2*m+1)]
        for j in W:
            if s <= 2*j*C:
                v = [row[j-1] for row in vals[:2*j+1]]
                for i,w in enumerate(W[j]):
                    cols[j,i].append(sum(a*b for a,b in zip(v,w)))
    bad = []
    for key, col in list(cols.items()) + [(("edge",i), c) for i,c in enumerate(edges)]:
        ok, order = newton_check(col)
        if not ok:
            bad.append((key, order))
    # Positive minors make the Bezout matrix positive definite. A nonreal
    # conjugate pair would give zero Hermitian quadratic form at (1,z,...).
    # At h=q+1 use the highest u coefficient of each minor.
    print("r", r, "base gamma", base, "minor coefficient columns", len(cols),
          "endpoint gamma columns", len(edges), "max Newton degree", 2*m*C,
          "failed positivity tests", bad,
          "all prime q, all h certified", not bad, flush=True)
```
