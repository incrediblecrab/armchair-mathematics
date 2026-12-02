```python
from functools import cache
from itertools import permutations
from math import comb, prod
import sympy as sp

@cache
def gamma(d, q, m):
    gauss = [[1]]
    for a in range(1, d + 1):
        p = gauss[-1]
        gauss.append([1] + [p[u] + q**(a-u)*p[u-1] for u in range(1, a)] + [1])

    # Top column of A H* = Z, indexed by remaining ranks (a,b).
    H = {(0, 0): [1]}
    for a in range(d + 1):
        for b in range(3):
            R = a + b
            if R == 0:
                continue
            h = [0]*R + [(-1)**R]
            for u in range(a + 1):
                for v in range(b + 1):
                    k = u + v
                    if k == 0:
                        continue
                    N = gauss[a][u] * (m if b == 2 and v == 1 else 1)
                    scale = -(-1)**k * N
                    for i, c in enumerate(H[a-u, b-v]):
                        for j in range(k + 1):
                            h[i+j] += scale*c
            assert h[-1] == 0 and h[:-1] == h[:-1][::-1]
            H[a,b] = h[:-1]

    h = H[d,2][:]
    D = d + 1
    g = []
    for i in range(D//2 + 1):
        c = h[i]
        g.append(c)
        for j in range(D - 2*i + 1):
            h[i+j] -= c * comb(D - 2*i, j)
    assert not any(h) and g[0] == q**comb(d,2)*(m-1)
    return tuple(g)

def sturm(g):
    t = sp.Symbol("t")
    G = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = G.exquo(G.gcd(G.diff()))
    seq = Q.sturm()
    def signs(vals):
        return [int(sp.sign(v)) for v in vals if v != 0]
    def var(s):
        return sum(a != b for a,b in zip(s, s[1:]))
    left = signs([(-1)**p.degree()*p.LC() for p in seq])
    right = signs([p.eval(0) for p in seq])
    return Q.degree(), left, right, var(left), var(right)

@cache
def det_terms(k):
    return [(p, (-1)**sum(p[i] > p[j] for i in range(k) for j in range(i+1,k)))
            for p in permutations(range(k))]

def bezout_minors(g):
    # Coefficient matrix of (G(t)G'(s)-G(s)G'(t))/(t-s).
    n = len(g)-1
    gp = [i*g[i] for i in range(1,n+1)] + [0]
    B = [[0]*n for _ in range(n)]
    for i in range(1,n+1):
        for j in range(i):
            c = g[i]*gp[j] - g[j]*gp[i]
            for h in range(i-j):
                B[i-1-h][j+h] += c
    return [sum(sign*prod(B[n-k+i][n-k+p[i]] for i in range(k))
                for p,sign in det_terms(k)) for k in range(1,n+1)]

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

for d in (7,5):
    n, D = (d+1)//2, comb(d,2)
    print("d =", d, flush=True)
    for q,m in [(2,2),(2,37),(7,2),(16,17),(2**16,2**16+1)]:
        g = gamma(d,q,m)
        deg, left, right, vl, vr = sturm(g)
        print("q,m =", (q,m), "G ascending =", g,
              "sqfree degree =", deg, "Sturm signs =", left, right,
              "variations =", (vl,vr), flush=True)

    # Every chain count has q-degree <= binom(d,2): its PG factor is a
    # Gaussian multinomial. It has m-degree <= 1 since a chain enters
    # uniform rank one at most once. Thus a k-minor has bidegree <=
    # (2*k*D, 2*k). Compute its entire shifted binomial-basis expansion.
    rows = [[] for _ in range(n)]
    for q in range(2, 2+2*n*D+1):
        g2, g3 = gamma(d,q,2), gamma(d,q,3)
        table = []
        for m in range(2, 2+2*n+1):
            g = tuple(a+(m-2)*(b-a) for a,b in zip(g2,g3))
            if q == 2:
                assert g == gamma(d,q,m)
            table.append(bezout_minors(g))
        for k in range(1,n+1):
            if q-2 <= 2*k*D:
                rows[k-1].append(differences([v[k-1] for v in table[:2*k+1]]))
    for k, block in enumerate(rows,1):
        cols = [differences(list(col)) for col in zip(*block)]
        coeff = {(i,j): c for j,col in enumerate(cols) for i,c in enumerate(col)}
        neg = [ij for ij,c in coeff.items() if c < 0]
        print("trailing Bezout minor", k, "at (2,2) =", coeff[0,0],
              "Newton coeff counts (+,0,-) =",
              (sum(c>0 for c in coeff.values()), sum(c==0 for c in coeff.values()), len(neg)),
              "first negative indices =", neg[:4], flush=True)
```
