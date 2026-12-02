```python
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

# In the copy-to-vertex matching graph, a vertex cover selecting W on
# the vertex side must also select every copy with an endpoint outside W.
edges = [(1 << i) | (1 << (3+j)) for i in range(3) for j in range(3)]
p3 = 3**np.arange(9)
states = (np.arange(3**9)[:, None] // p3) % 3
rank = np.full(len(states), 6)
for W in range(64):
    outside = [i for i, e in enumerate(edges) if e & ~W]
    rank = np.minimum(rank, W.bit_count() + states[:, outside].sum(axis=1))

flat = np.ones(len(states), dtype=bool)
for e in range(9):
    I = np.flatnonzero(states[:, e] < 2)
    flat[I] &= rank[I + p3[e]] > rank[I]
levels = [states[flat & (rank == k)] for k in range(7)]
print("flat types by rank:", [len(v) for v in levels], flush=True)
bits = 1 << np.arange(9)
support = [(v != 0) @ bits for v in levels]
full = [(v == 2) @ bits for v in levels]
matching = sum(1 << e for e in (0, 4, 8))
pop = np.array([i.bit_count() for i in range(512)])
relations = {}
for k in range(1, 7):
    for j in range(k):
        row, col = np.nonzero(
            ((support[j][None, :] & ~support[k][:, None]) == 0) &
            ((full[j][None, :] & ~full[k][:, None]) == 0))
        choices = (support[k][row] ^ full[k][row]) & ~support[j][col]
        relations[j,k] = (row, col, pop[choices & matching],
                          pop[choices & (511 ^ matching)])

# Props. 4.6-4.7 expanded over strict chains. A gap d contributes
# (-1)^(d+1)(1+...+x^d), except that the final sum ends at x^(d-1).
weights = []
for m in range(32):
    ranks = [0] + [i+1 for i in range(5) if m >> i & 1] + [6]
    gaps = np.diff(ranks)
    w = np.array([(-1)**(6 + len(gaps))], dtype=np.int64)
    for i, d in enumerate(gaps):
        w = np.convolve(w, np.ones(d + (i < len(gaps)-1), dtype=np.int64))
    weights.append(w)
weights = np.array(weights)

def compute(a, b):
    # Every partial chain extends to a maximal chain, and each maximal
    # chain is determined by an ordered basis. This bounds all flag counts.
    assert (3*a + 6*b)**6 * int(np.abs(weights).sum()) < 2**63
    dp = [np.ones((1,1), dtype=np.int64)]
    for k in range(1, 7):
        blocks = []
        for j in range(k):
            row, col, i, h = relations[j,k]
            M = csr_matrix((a**i * b**h, (row,col)),
                           shape=(len(levels[k]), len(levels[j])))
            blocks.append(M @ dp[j])
        dp.append(np.column_stack(blocks))
    f = dp[6][0]
    assert len(f) == 32 and f[0] == 1
    H = tuple(map(int, f @ weights))
    assert H == H[::-1]
    g0 = H[0]
    g1 = H[1] - 5*g0
    g2 = H[2] - 10*g0 - 3*g1
    # Independent conversion from the flag counts via Theorem 4.9.
    beta = list(map(int, f))
    for i in range(5):
        for m in range(32):
            if m & (1 << i):
                beta[m] -= beta[m ^ (1 << i)]
    g = [0]*3
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[31 ^ s]
    assert g == [g0,g1,g2]
    return tuple(g), H

grid = {(a,b): compute(a,b)[0] for a in range(3,7) for b in range(3,10)}
u,v = sp.symbols("u v")  # a=3+u, b=3+v
def vandermonde(n):
    return sp.Matrix([[i**j for j in range(n)] for i in range(n)])
A = vandermonde(4).inv()
B = vandermonde(7).inv()
G = []
for k in range(3):
    values = sp.Matrix(4,7,lambda i,j: grid[int(i)+3,int(j)+3][k])
    C = A * values * B.T
    G.append(sp.Poly.from_dict({(i,j): C[i,j] for i in range(4)
                               for j in range(7) if C[i,j]}, (u,v), domain=sp.ZZ))
    print("gamma", k, "coefficients by increasing powers of u, then v:", C.tolist())
D = G[1]**2 - 4*G[0]*G[2]
for a,b in [(3,3),(3,9),(6,3),(8,11),(12,4)]:
    g,H = compute(a,b)
    assert g == tuple(int(p.eval({u:a-3,v:b-3})) for p in G)
    print("a,b =", a,b, "gamma =", g, "H ascending =", H,
          "discriminant =", g[1]**2 - 4*g[0]*g[2])
def stats(p):
    c = p.coeffs()
    return (p.degree_list(),len(c),min(c),sum(1 for h in c if h<0),p.coeff_monomial(1))
print("shifted discriminant (bidegree, #nonzero, min nonzero, #negative, constant):", stats(D))
if min(D.coeffs()) < 0:
    for name, expr in [("b>=a", D.as_expr().subs(v,u+v)),
                       ("a>=b", D.as_expr().subs(u,u+v))]:
        print(name, stats(sp.Poly(expr,u,v)))
    for a in [3,4,5,6,7,10,20,50,100,1000]:
        p = sp.Poly(D.as_expr().subs(u,a-3), v)
        print("a =", a, "roots in b>=3:", p.intervals(inf=0,eps=sp.Rational(1,1000)),
              "sign at b=3:", sp.sign(p.eval(0)))
```
