```python
import sympy as s

n = 9
m = s.symbols("m", positive=True)
F = [{(i + 1) % n} for i in range(n)]
def reach(F):
    return [A.union(*(F[j] for j in A)) for A in F]
def signed(F):
    R = reach(F)
    return s.Matrix(n, n, lambda i, j:
        1 if int(j) in F[int(i)] else -1 if int(j) in R[int(i)] else 0)

R = reach(F)
M0 = signed(F)
M = M0.copy()
M[0, 2] += 1/m
I, one = s.eye(n), s.ones(n, 1)
def crosses(i, j):
    start = (int(i) - 1) % n
    return (-start) % n < (int(j) - start) % n

B = s.Matrix(n, n, lambda i, j: m - int(crosses(i, j)))
assert (M*B-I).applyfunc(s.cancel) == s.zeros(n)
x = B*one
print("inverse entries:", set(B), "; x =", list(x))

for u, v in [(4, 7), (7, 4)]:
    K, = F[v] - R[u]
    L, = {i for i in range(n) if u in F[i] and v not in R[i]}
    c = 1 + int(v in R[u])
    assert {u, v, K, L}.isdisjoint({0, 2})
    G = [A.copy() for A in F]
    G[u].add(v)
    N = signed(G) + M-M0
    U = I[:, u].row_join(-I[:, L])
    W = (c*I[v, :] - I[K, :]).col_join(I[v, :])
    assert N == M + U*W
    S = s.eye(2) + W*B*U
    D = s.factor(S.det())
    H = (D*B - B*U*S.adjugate()*W*B).applyfunc(s.factor)
    assert (N*H-D*I).applyfunc(s.cancel) == s.zeros(n)
    assert H[v, u] == B[v, u]
    xp_v = s.factor((H[v, :]*one)[0]/D)
    print("u,v,K,L,c =", (u,v,K,L,c), "; D =", D, "; x'[v] =", xp_v)

    # Certify infeasibility for arbitrary independently chosen positive weights,
    # not just failure of the specific refit N⁻¹1. Use a single adjugate row.
    y = H[v, :]
    assert (y*N-D*I[v, :]).applyfunc(s.cancel) == s.zeros(1, n)
    t = s.symbols("t", nonnegative=True)
    def nonnegative_for_m_ge_3(f):
        return all(a >= 0 for a in s.Poly(f.subs(m, t+3), t).all_coeffs())
    assert all(nonnegative_for_m_ge_3(f) for f in y)
    assert nonnegative_for_m_ge_3(-D-1)
    print("dual y =", list(y), "; y*N =", D, "* e_"+str(v)+"^T")
```
