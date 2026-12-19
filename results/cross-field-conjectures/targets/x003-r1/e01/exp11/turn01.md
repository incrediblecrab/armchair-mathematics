```python
from collections import Counter
from fractions import Fraction
from itertools import product
from sympy import Matrix

M = ((3, -2, 1), (1, 3, -2), (-2, 1, 3))  # columns

def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1],
            a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])

def cof(B):
    a, b, c = B
    return (cross(b, c), cross(c, a), cross(a, b))

def det(B):
    return sum(x*y for x, y in zip(B[0], cross(B[1], B[2])))

def norm(x):
    return sum(map(abs, x))

def systole(B):
    # Store columns as rows for SymPy's exact row-LLL.
    R = tuple(tuple(map(int, row)) for row in Matrix(B).lll().tolist())
    D = abs(det(R))
    assert D == abs(det(B))
    w = min(R, key=norm)
    U = best = norm(w)
    # If x = sum_i t_i R_i and ||x||_1 <= U, Cramer's rule gives
    # |t_i| <= U ||cof(R)_i||_infinity / D.
    h = tuple(U * max(map(abs, c)) // D for c in cof(R))
    a, b, c = R
    for i, j, k in product(*(range(-s, s+1) for s in h)):
        if (i, j, k) <= (0, 0, 0):  # one vector from each +/- pair
            continue
        x = tuple(i*A + j*B + k*C for A, B, C in zip(a, b, c))
        length = norm(x)
        if length < best:
            best, w = length, x
    return best, dict(reduced_columns=R, initial_bound=U, box=h, witness=w)

def covers(N):
    # Normalize at the first odd entry; earlier entries must be even.
    for p in range(3):
        j, k = [i for i in range(3) if i != p]
        for u, v in product(range(0, N, 2 if j < p else 1),
                            range(0, N, 2 if k < p else 1)):
            q = [0]*3
            q[p], q[j], q[k] = 1, u, v
            A = (tuple(N*x for x in M[p]),
                 tuple(y-u*x for x, y in zip(M[p], M[j])),
                 tuple(z-v*x for x, z in zip(M[p], M[k])))
            yield tuple(q), A

assert det(M) == 38
assert (systole(M)[0], systole(cof(M))[0]) == (6, 19)
for N in (8, 64):
    D = 38*N
    hist = Counter()
    best = -1
    for q, A in covers(N):
        assert abs(det(A)) == D
        a, primal = systole(A)
        b, dual = systole(cof(A))
        score = a*b
        hist[score] += 1
        if score > best:
            best = score
            record = dict(character=q, columns=A, F=a, F_cofactor=b,
                          dual_systole=str(Fraction(b, D)),
                          primal_certificate=primal, scaled_dual_certificate=dual)
    assert hist.total() == 7*N*N//4
    print("N =", N, "distinct kernels =", hist.total(),
          "above 3 =", sum(n for s, n in hist.items() if s > 3*D),
          "at 3 =", hist[3*D], "maximum =", Fraction(best, D),
          "top (numerator, multiplicity) =", sorted(hist.items(), reverse=True)[:5],
          flush=True)
    print("Maximizer:", record, flush=True)
```
