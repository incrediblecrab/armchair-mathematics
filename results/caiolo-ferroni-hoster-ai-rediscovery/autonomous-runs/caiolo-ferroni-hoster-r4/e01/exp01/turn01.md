```python
from functools import cache
from itertools import permutations
from math import comb, prod
from fractions import Fraction
import sympy as sp

def signed_inverse(z):
    h = len(z)
    inv = [[0] * h for _ in range(h)]
    for j in range(h):
        inv[j][j] = 1
        for i in range(j):
            inv[j][i] = -sum(z[j][k] * inv[k][i] for k in range(i, j))
    return [[(-1)**(j-i) * inv[j][i] for i in range(j+1)] for j in range(h)]

@cache
def projective_weights(p, q):
    z = [[1]]
    for j in range(1, p+1):
        row = z[-1]
        z.append([1] + [row[i-1] + q**i * row[i] for i in range(1, j)] + [1])
    return signed_inverse(z)

@cache
def uniform_weights(s, n):
    return signed_inverse([[comb(n if j == s else j, i) for i in range(j)] + [1]
                           for j in range(s+1)])

def gamma(p, s, q, n):
    A, B = projective_weights(p, q), uniform_weights(s, n)
    H = {(0, 0): [1]}
    for j in range(p+1):
        for l in range(s+1):
            if j+l == 0:
                continue
            h = [A[j][0] * B[l][0]] + [0] * (j+l-1)
            for i in range(j+1):
                for k in range(l+1):
                    d = j+l-i-k
                    if d < 2:
                        continue
                    w = A[j][i] * B[l][k]
                    for e, v in enumerate(H[i, k]):
                        for shift in range(1, d):
                            h[e+shift] += w*v
            H[j, l] = h
    h = H[p, s][:]
    D = p+s-1
    g = []
    for k in range(D//2+1):
        v = h[k]
        g.append(v)
        for i in range(D-2*k+1):
            h[i+k] -= v*comb(D-2*k, i)
    assert not any(h)
    assert g[0] == q**comb(p, 2) * comb(n-1, s-1)
    return g

@cache
def det_terms(k):
    return [(u, (-1)**sum(u[i] > u[j] for i in range(k) for j in range(i+1, k)))
            for u in permutations(range(k))]

def hermite(g):
    m, a = len(g)-1, g[-1]
    # Monic polynomial a^(m-1) G(y/a): its roots are a times the roots of G.
    b = [1] + [a**(i-1)*g[m-i] for i in range(1, m+1)]
    S = [m]
    for j in range(1, 2*m-1):
        S.append(-sum(b[i]*S[j-i] for i in range(1, min(m, j-1)+1))
                 - (j*b[j] if j <= m else 0))
    return [sum(sign*prod(S[i+u[i]] for i in range(k))
                for u, sign in det_terms(k)) for k in range(2, m+1)]

def differences(row):
    row = list(row)
    out = []
    while row:
        out.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]
    return out

def test(p, s):
    m, n0 = (p+s-1)//2, s+1
    dq, dn = comb(p, 2), s-1
    # Each gamma coefficient has bidegree <= (dq,dn).
    # In q the bound telescopes: deg A[j,i] = binom(j,2)-binom(i,2).
    # In n only a strict step into uniform rank s can contribute n-dependence.
    # A k-by-k scaled Hermite determinant has degree k(k-1) in the gamma
    # coefficients, since each Newton sum S[j] is homogeneous of degree j.
    weights = [1] + [k*(k-1) for k in range(2, m+1)]
    Q, N = dq*max(weights), dn*max(weights)
    tables = [[] for _ in weights]
    t = sp.symbols("t")
    g0 = gamma(p, s, 2, n0)
    P = sp.Poly.from_list(g0[::-1], t)
    print("PG dimension, uniform rank, q, n, gamma ascending, distinct negative roots:",
          p-1, s, 2, n0, g0, P.count_roots(-sp.oo, 0), flush=True)
    for u in range(Q+1):
        q = 2+u
        initial = [gamma(p, s, q, n0+v) for v in range(dn+1)]
        ng = [differences(col) for col in zip(*initial)]
        assert gamma(p, s, q, n0+dn+1) == [
            sum(c*comb(dn+1, j) for j, c in enumerate(col)) for col in ng]
        rows = [[] for _ in weights]
        for v in range(N+1):
            g = [sum(c*comb(v, j) for j, c in enumerate(col)) for col in ng]
            vals = [g[-1]] + hermite(g)
            if g[-1] > 0 and min(vals[1:]) < 0 and len(sp.factorint(q)) == 1:
                k = next(k for k in range(2, m+1) if vals[k-1] < 0)
                print("COUNTEREXAMPLE: PG dimension, s, q, n, gamma, minor order, "
                      "unscaled Hermite minor:", p-1, s, q, n0+v, g, k,
                      Fraction(vals[k-1], g[-1]**(k*(k-1))), flush=True)
                return True
            for row, value in zip(rows, vals):
                row.append(value)
        for table, row, w in zip(tables, rows, weights):
            if u <= dq*w:
                table.append(differences(row[:dn*w+1]))
    for name, table in zip(["leading gamma"] + [f"D{k}" for k in range(2, m+1)], tables):
        coeffs = [(i, j, c) for j, col in enumerate(zip(*table))
                  for i, c in enumerate(differences(col))]
        neg = [(i, j) for i, j, c in coeffs if c < 0]
        print(name, "base value", table[0][0],
              "mixed Newton coefficients (+,0,-):",
              (sum(c > 0 for _, _, c in coeffs), sum(c == 0 for _, _, c in coeffs), len(neg)),
              "first negative indices", neg[:4], flush=True)
    return False

if not test(7, 2):
    test(4, 3)
```
