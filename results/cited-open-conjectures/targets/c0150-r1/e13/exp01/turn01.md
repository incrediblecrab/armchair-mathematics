```python
from functools import cache
from math import gcd, lcm
import sympy as sp

q = sp.symbols("q")
def poly(x):
    return sp.Poly(x, q, domain=sp.ZZ)

one, zero, Q = poly(1), poly(0), poly(q)

@cache
def D(k):
    return one if k == 0 else D(k-1) * (one - Q**k)

@cache
def gaussian(n, a):
    if a == 0 or a == n:
        return one
    return gaussian(n-1, a-1) + Q**a * gaussian(n-1, a)

# Entry i stores D_i times the coefficient of t^i.
def product(A, B):
    C = [zero] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            C[i+j] += gaussian(i+j, i) * a * b
    return C

sizes, children, R = [], [], []
def forests(m, first=0):
    if m == 0:
        yield ()
        return
    for u in range(first, len(sizes)):
        if sizes[u] > m:
            break
        for tail in forests(m - sizes[u], u):
            yield (u,) + tail

for s in range(1, 7):
    for ch in list(forests(s-1)):
        A = [one]
        for u in ch:
            A = product(A, R[u])
        # R_U = product R_child - t^s sum_i [t^i](product R_child) p_{s-i}.
        top = -sum((a * gaussian(s, i) * D(s-i-1)
                    for i, a in enumerate(A)), zero)
        R.append(A + [top])
        sizes.append(s)
        children.append(ch)

assert [sizes.count(s) for s in range(1, 7)] == [1, 1, 2, 4, 9, 20]
assert sum(sizes) == 190
print("Rooted inventories (zero-based child IDs):", list(enumerate(children)))

def primitive(v):
    den = lcm(*(int(x.q) for x in v))
    entries = [int(x * den) for x in v]
    g = gcd(*entries)
    return sp.Matrix([x // g for x in entries])

def kernel(M):
    cols = [primitive(v) for v in M.nullspace()]
    return sp.Matrix.hstack(*cols) if cols else sp.zeros(M.cols, 0)

def coefficient_matrix(polys, height):
    return sp.Matrix([[int(p.nth(i)) for p in polys] for i in range(height)])

@cache
def cyclo(r):
    return poly(sp.cyclotomic_poly(r, q))

@cache
def possible_r(degree):
    # phi(r)^2 >= r/2, by multiplying the prime-power bounds.
    limit = max(6, 2 * degree**2)
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] == p:
            for j in range(p, limit + 1, p):
                phi[j] -= phi[j] // p
    return [(r, phi[r]) for r in range(7, limit + 1) if phi[r] <= degree]

K = kernel(sp.Matrix([sizes]))
H = [[zero] for _ in sizes]
survivors = []
for k in range(1, 191):
    # H[u][k] = D_k [t^k](t R'_u/R_u), with no division by k.
    for u, s in enumerate(sizes):
        h = R[u][k].mul_ground(k) if k <= s else zero
        for i in range(1, min(s, k-1) + 1):
            h -= gaussian(k, i) * R[u][i] * H[u][k-i]
        H[u].append(h)
    degree = k*(k-1)//2
    P = [h[k] for h in H]
    assert all(p.is_zero or p.degree() <= degree for p in P)
    M = coefficient_matrix(P, degree+1) * K
    piv = M.to_DM().rref_den()[2]
    rank = len(piv)
    hits = []
    if rank:
        basis = [sp.Poly.from_list(list(reversed(list(M[:, j]))), q, domain=sp.ZZ)
                 for j in piv]
        for r in range(max(1, 24-k), 7):
            hits.append((r, rank))
        for r, phi in possible_r(max(int(p.degree()) for p in basis)):
            if r+k < 24:
                continue
            f = cyclo(r)
            # At r>6 every unscaled log coefficient is regular. Remove
            # the zero introduced by D_k itself if r <= k.
            stripped = [p.exquo(f**(k//r)) if r <= k else p for p in basis]
            residues = [p.rem(f) for p in stripped]
            loss = rank - coefficient_matrix(residues, phi).to_DM().rank()
            if loss:
                hits.append((r, loss))
    survivors.extend((k, k+r, loss) for r, loss in hits)
    print("k", k, "kernel", K.cols, "->", K.cols-rank,
          "surviving (r, extra kernel dimension)", hits, flush=True)
    if rank == K.cols:
        break
    if rank:
        K = K * kernel(M)
        K = sp.Matrix.hstack(*(primitive(K[:, j]) for j in range(K.cols)))
else:
    raise ArithmeticError("did not reach full rank")
print("Surviving (first discrepancy k, tree order n, extra dimension):", survivors)
```
