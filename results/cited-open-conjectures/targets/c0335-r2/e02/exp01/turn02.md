```python
import networkx as nx
import sympy as sp

z = sp.symbols("z")
Z = sp.Poly(z, z, domain=sp.ZZ)

def charpoly(M):
    return sp.Poly.from_list(M.charpoly(z).all_coeffs(), z, domain=sp.ZZ)

def minor(M, deleted):
    keep = [i for i in range(M.rows) if i not in deleted]
    return M.extract(keep, keep)

# Check the Green-entry prediction as a rational-function identity, not at
# sampled values of z. All matrices here come directly from shortest paths.
Q = [Z**0, Z + 2]
for k in range(1, 4):
    Q.append((3*Z + 2)*Q[-1] - 2*Z**2*Q[-2])

for h in range(2, 5):
    N = 3*2**h - 2
    u = 3*2**(h-1) - 2
    F = nx.Graph()
    F.add_edges_from((0 if v <= 3 else (v-2)//2, v) for v in range(1, N))
    distances = dict(nx.all_pairs_shortest_path_length(F))
    D = sp.Matrix(N, N, lambda i, j: distances[i][j])
    p = charpoly(D)
    p1 = charpoly(minor(D, {u}))
    prev = None
    for k in range(h):
        v = u + 2**k
        # k = h-1-ell; k=0 means sibling holes.
        pair = charpoly(minor(D, {u, v}))
        A = D.copy()
        A[u, u] += 1
        A[v, v] += 1
        A[u, v] -= 1
        A[v, u] -= 1
        r = charpoly(A)
        # For R=(zI-D)^(-1), (p-r)/(2p) = R_uu-R_uv by the
        # determinant lemma. Jacobi independently gives the two-hole minor.
        assert 4*p*pair == (p-r)*(4*p1-p+r)
        if k == 0:
            assert (Z+2)*(p-r) == 2*p
        else:
            # R_uv(k)-R_uv(k-1) = 2 z^(2k-1)/(Q_k Q_{k+1}).
            assert (r-prev)*Q[k]*Q[k+1] == 4*Z**(2*k-1)*p
        prev = r
        if h == 3 and k in (0, 1):
            factors = [f for f, m in pair.factor_list()[1] if f.nth(0) < 0]
            assert len(factors) == 1
            f = factors[0]
            a = 2**f.degree()*f.eval(sp.Rational(149, 2))
            print("h=3", "siblings" if k == 0 else "cousins",
                  "Perron factor (descending coefficients):", f.all_coeffs(),
                  "2^deg f(149/2) =", a)
    print("h =", h, ": all", h, "two-hole minor identities and",
          h-1, "adjacent separation identities hold identically.")
print("Q_1,...,Q_4 =", [q.as_expr() for q in Q[1:]])
```
