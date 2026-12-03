```python
import sympy as s

# Keep the entire signed support of a directed cycle, changing just one
# coefficient from -1 to -1+1/m. The perturbation is outside all six
# special vertices for the two insertions, not only outside the endpoints.
n = 9
m = s.symbols('m', positive=True)
F = [{(i+1) % n} for i in range(n)]
def reach(F):
    return [A.union(*(F[j] for j in A)) for A in F]
def signed(F):
    R = reach(F)
    return s.Matrix(n,n,lambda i,j: 1 if j in F[i] else -1 if j in R[i] else 0)

R = reach(F)
M0 = signed(F)
M = M0.copy()
M[0,2] += 1/m
I = s.eye(n)
one = s.ones(n,1)

# Following the cycle from row i-1 to row j crosses the perturbed row
# either zero or one times before picking up the coefficient of gap j.
def crosses(i,j):
    start = (i-1) % n
    return (-start) % n < (j-start) % n
B = s.Matrix(n,n,lambda i,j: m-int(crosses(i,j)))
assert (M*B-I).applyfunc(s.cancel) == s.zeros(n)
x = B*one
print("inverse entries:",set(B),"; x =",list(x))

for u,v in [(4,7),(7,4)]:
    K, = F[v]-R[u]
    L, = {i for i in range(n) if u in F[i] and v not in R[i]}
    c = 1+int(v in R[u])
    G = [A.copy() for A in F]
    G[u].add(v)
    N = signed(G) + M-M0
    U = I[:,u].row_join(-I[:,L])
    W = (c*I[v,:]-I[K,:]).col_join(I[v,:])
    assert N == M+U*W
    S = s.eye(2)+W*B*U
    D = s.factor(S.det())
    adj = S.adjugate()
    H = (D*B - B*U*adj*W*B).applyfunc(s.factor)
    assert (N*H-D*I).applyfunc(s.cancel)==s.zeros(n)
    assert H[v,u] == B[v,u]
    xp = (H*one/D).applyfunc(s.factor)
    print("u,v,K,L,c =", (u,v,K,L,c), "; D =",D, "; x'[v] =",xp[v])

    # Strict global duals would show that failure here is not an artifact
    # of calling the nonsingularity/refit criterion without minimal order.
    y = (-one.T*H/D).applyfunc(s.factor)
    assert (y*N+one.T).applyfunc(s.cancel)==s.zeros(1,n)
    print("exact strict-dual candidate -1ᵀN⁻¹:",list(y))
    print("at m=3: min(y) =",min(y.subs(m,3)), "; x'[v] =",xp[v].subs(m,3))
```
