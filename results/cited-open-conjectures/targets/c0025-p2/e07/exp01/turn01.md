```python
from fractions import Fraction
from functools import cache
from math import prod

# Type (k,r,b): nondegenerate rank k, radical dimension r, and
# determinant (-1)^b of the nondegenerate quadratic form, modulo squares.
# Ambient Q = z^2 + sum(x_i*y_i), so norm 1 has split perpendicular.
@cache
def O(k, b):
    if k == 0:
        assert b == 0
        return 1
    h = k // 2
    if k % 2:
        return 2 * 3**(h*h) * prod(3**(2*i)-1 for i in range(1, h+1))
    eps = (-1)**((h+b) % 2)
    return 2 * 3**(h*(h-1)) * (3**h-eps) * prod(
        3**(2*i)-1 for i in range(1, h))

@cache
def singular_nonzero(k, b):
    if k == 0:
        return 0
    z = 3**(k-1)-1
    if k % 2 == 0:
        z += 2 * (-1)**((k//2+b) % 2) * 3**(k//2-1)
    return z

@cache
def isotropic_frames(s, k, r, b):
    if s == 0:
        return 1
    if s > r + k//2:
        return 0
    # After choosing the first vector v, continue in v^perp/<v>.
    ways = 0
    if r:
        ways += (3**r-1) * isotropic_frames(s-1, k, r-1, b)
    outside = singular_nonzero(k, b)
    if outside:
        ways += 3**r * outside * isotropic_frames(s-1, k-2, r, b^1)
    return 3**(s-1) * ways

@cache
def embeddings(X, Y):
    k, r, b = X
    h, t, e = Y
    l, f = h-k, e^b
    if l < 0 or (l == 0 and f) or k+r > h+t:
        return 0
    nd = O(h, e) // O(l, f)
    return nd * 3**(t*k) * isotropic_frames(r, l, t, f)

def orbit_moment(n, vdet, U, W):
    k, r, b = U
    h, s, e = W
    l = n-k-h-2*(r+s)
    f = vdet ^ b ^ e ^ ((r+s) % 2)
    if l < 0 or (l == 0 and f):
        return 0
    # The pointwise stabilizer has the determinant/spinor image of O(l,f):
    # its remaining kernel is a 3-group. An extension acting negatively
    # on W negates its nondegenerate part and s entire hyperbolic planes.
    det, spin = h % 2, e ^ (s % 2)
    if l >= 2:
        return 1
    if l == 1:
        return 2 if spin == det*f else 0
    return 4 if det == spin == 0 else 0

def invert(rows, smaller):
    for j in reversed(range(len(rows))):
        R = rows[j]
        if R:
            for i, mult in smaller[j]:
                T = rows[i]
                for w, v in R.items():
                    z = T.get(w, 0) - mult*v
                    assert z >= 0, (i, j, w, z)
                    if z:
                        T[w] = z
                    else:
                        del T[w]
    return rows

@cache
def norm_lines(X, a):
    k, r, b = X
    if k == 0:
        return 0
    h = k//2
    eps = (-1)**((h+b) % 2)
    if k % 2:
        count = 3**(k-1) + eps*(1 if a == 1 else -1)*3**h
    else:
        count = 3**(k-1) - eps*3**(h-1)
    return 3**r * count // 2

def run(m):
    n, vdet = 2*m+1, m % 2
    order = O(n, vdet)//4
    V = (n, 0, vdet)
    types = sorted(((k, r, b)
                    for k in range(n+1)
                    for r in range((n-k)//2+1)
                    for b in range(2 if k else 1)
                    if n > k+2*r or vdet == (b ^ (r % 2))),
                   key=lambda X: (X[0]+X[1], X))
    aut = [embeddings(U, U) for U in types]
    smaller = [[] for _ in types]
    for j, Y in enumerate(types):
        for i in range(j):
            num = embeddings(types[i], Y)
            if num:
                q, rem = divmod(num, aut[i])
                assert rem == 0
                smaller[j].append((i, q))

    # Integer moments: sum over Omega of the product of the two subspace
    # counts (unlabelled in each eigenspace). Invert one axis at a time.
    rows = [{} for _ in types]
    for i, U in enumerate(types):
        for j, W in enumerate(types):
            mom = orbit_moment(n, vdet, U, W)
            if mom:
                q, rem = divmod(order*mom, aut[i]*aut[j])
                assert rem == 0 and q > 0
                rows[i][j] = q
    invert(rows, smaller)
    trans = [{} for _ in types]
    for i, row in enumerate(rows):
        for j, v in row.items():
            trans[j][i] = v
    invert(trans, smaller)  # trans[j][i]: exact minus type j, plus type i

    D = [0, 0]
    total = 0
    moments = [0]*5
    for j, row in enumerate(trans):
        W = types[j]
        for i, count in row.items():
            U = types[i]
            assert (U[0]+U[1]) % 2 == 1 and (W[0]+W[1]) % 2 == 0
            x, y = (norm_lines(U, a)+norm_lines(W, a) for a in (1, 2))
            total += count
            for t, val in enumerate((x, y, x*x, x*y, y*y)):
                moments[t] += count*val
            D[0] += count*(x == 0)
            D[1] += count*(y == 0)
    assert total == order
    # Each norm action is transitive, has rank 3, and ordered mixed-norm
    # pairs have two orbits (perpendicular or not).
    assert moments == [order*v for v in (1, 1, 3, 2, 3)]
    if n in (7, 9):
        # Independent check of every g^2=1 cell: choose a nondegenerate
        # minus space of even dimension and square determinant. It uniquely
        # determines g, and its orbit size is known without inversion.
        for j, (h, s, e) in enumerate(types):
            for i, (k, r, b) in enumerate(types):
                if k+h+r+s == n:
                    eligible = r == s == e == 0 and h % 2 == 0 and b == vdet
                    expected = O(n, vdet)//(O(k, b)*O(h, e)) if eligible else 0
                    assert trans[j].get(i, 0) == expected
        assert trans[types.index((0, 0, 0))][types.index(V)] == 1
    out = []
    for a, d in enumerate(D, 1):
        p = Fraction(d, order)
        margin = 325*d-89*order
        print(f"n={n} norm={a} delta={p} approx={float(p):.12f} "
              f"comparison={'above' if margin > 0 else 'equal' if margin == 0 else 'below'}",
              flush=True)
        if margin <= 0:
            print("D =", d, "|Omega| =", order, "325D =", 325*d,
                  "89|Omega| =", 89*order, flush=True)
        out.append((p, n, a))
    return out

results = []
for m in range(3, 13):
    results.extend(run(m))
target = [v for v in results if v[1] >= 11]
print("target minimum (delta,n,norm):", min(target))
print("target maximum (delta,n,norm):", max(target))
print("exact minimum gap:", min(target)[0] - Fraction(89, 325))
```
