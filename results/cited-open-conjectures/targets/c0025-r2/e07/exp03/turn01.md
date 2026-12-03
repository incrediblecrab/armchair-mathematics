```python
from fractions import Fraction
from functools import cache
from math import prod

# Type (r,a,d): nondegenerate rank r, radical dimension a,
# determinant square class d = +1 or -1 on the nondegenerate quotient.
# Use Q(x) = sum(x_i^2), so the ambient determinant class is +1.
def div(x, y):
    q, rem = divmod(x, y)
    assert rem == 0, (x, y)
    return q

@cache
def orth(n, d):
    if n == 0:
        assert d == 1
        return 1
    h = n // 2
    if n % 2:
        return 2 * 3**(h*h) * prod(3**(2*i)-1 for i in range(1, h+1))
    return (2 * 3**(h*(h-1)) * (3**h - (-1)**h*d)
            * prod(3**(2*i)-1 for i in range(1, h)))

@cache
def inj(n, k):
    return prod(3**n - 3**i for i in range(k))

@cache
def aut(u):
    r, a, d = u
    return orth(r, d) * inj(a, a) * 3**(r*a)

@cache
def nd_embeddings(u, n, D):
    r, a, d = u
    c = n - r - 2*a
    e = D*d*(-1)**a
    if c < 0 or (c == 0 and e != 1):
        return 0
    # Complete the radical frame to a hyperbolic summand.
    stabilizer = orth(c, e) * 3**(a*c + a*(a-1)//2)
    return div(orth(n, D), stabilizer)

@cache
def copies(u, w):
    r, a, d = u
    R, b, D = w
    if r+a > R+b:
        return 0
    count = 0
    # j is the kernel dimension of the projection of u to w/rad(w).
    for j in range(min(a, b)+1):
        kernels = div(inj(a, j), inj(j, j))
        lifts = inj(b, j) * 3**(b*(r+a-j))
        count += kernels * nd_embeddings((r, a-j, d), R, D) * lifts
    return div(count, aut(u))

def coset_factor(u, v, n):
    r, a, d = u
    R, b, D = v
    c = n - r - R - 2*(a+b)
    e = d*D*(-1)**(a+b)
    if c < 0 or (c == 0 and e != 1):
        return 0
    if c >= 2:
        return 1  # O(c,e) realizes all four determinant/spinor pairs.
    # Extend -I on v by -I on the hyperbolic partners of its radical.
    s = ((-1)**R, D*(-1)**b)
    if c == 1:
        return 2 if s in ((1, 1), (-1, e)) else 0
    return 4 if s == (1, 1) else 0

def left_solve(A, M):
    rows = [list(row) for row in M]
    for i in reversed(range(len(A))):
        assert A[i][i] == 1 and not any(A[i][:i])
        for j in range(i+1, len(A)):
            if (k := A[i][j]):
                rows[i] = [x-k*y for x, y in zip(rows[i], rows[j])]
    return rows

def test(m):
    n = 2*m+1
    order = div(orth(n, 1), 4)
    types = []
    for dim in range(n+1):
        for r in range(dim+1):
            for d in ((1, -1) if r else (1,)):
                u = (r, dim-r, d)
                if nd_embeddings(u, n, 1):
                    types.append(u)

    A = [[copies(u, w) for w in types] for u in types]
    M = [[div(order*coset_factor(u, v, n), aut(u)*aut(v))
          for v in types] for u in types]
    # M = A P A^t, with P counting actual group elements, not probabilities.
    P = list(zip(*left_solve(A, zip(*left_solve(A, M)))))
    occupied = [(u, v, k) for u, row in zip(types, P)
                for v, k in zip(types, row) if k]
    assert sum(k for u, v, k in occupied) == order
    assert all(k > 0 and (u[0]+u[1]) % 2 == 1 and (v[0]+v[1]) % 2 == 0
               for u, v, k in occupied)

    for t in (1, -1):
        Nt = {u: 3**a * nd_embeddings((1, 0, t), r, d)
              for u in types for r, a, d in [u]}
        D = sum(k for u, v, k in occupied if Nt[u] == Nt[v] == 0)
        fixed_vectors = sum(k*(Nt[u]+Nt[v]) for u, v, k in occupied)
        assert fixed_vectors == 2*order  # two vectors per fixed target line
        moments = [0]*5
        for u, v, k in occupied:
            X, Y = 3**(u[0]+u[1]), 3**(v[0]+v[1])
            S = X-1-Nt[u]
            T = S*(X-3)
            for i, z in enumerate((S, S*(Y-1), T, T*(Y-1), T*(Y-1)*(Y-3))):
                moments[i] += k*z
        moments = tuple(Fraction(z, order) for z in moments)
        if m >= 5:
            assert moments == (2, 6, 18, 54, 486)
        print(f"m={m} norm={t%3} D={D} |G|={order} delta={Fraction(D,order)}"
              f" moments={','.join(map(str,moments))}", flush=True)

for m in range(2, 8):
    test(m)

weighted_positive = Fraction(3**2, 27+2*3)
bound = (2-Fraction(6, 8))/2 - Fraction(18, 48)*(1-weighted_positive)
print("stable weighted P(Y>1) >=", weighted_positive,
      "delta >=", bound, "gap above 89/325 >=", bound-Fraction(89, 325))
```
