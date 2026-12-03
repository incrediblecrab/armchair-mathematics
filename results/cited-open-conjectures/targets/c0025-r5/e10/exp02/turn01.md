```python
from fractions import Fraction
from itertools import product
import numpy as np

def field(p, mod):
    # Polynomial basis; mod lists the lower coefficients of the monic modulus.
    e = len(mod)
    s = p**e
    digits = [[x // p**i % p for i in range(e)] for x in range(s)]
    def pack(v):
        return sum((x % p) * p**i for i, x in enumerate(v))
    add = np.empty((s, s), dtype=np.int16)
    mul = np.empty_like(add)
    for x, u in enumerate(digits):
        for y, v in enumerate(digits):
            add[x, y] = pack([a+b for a, b in zip(u, v)])
            w = [0] * (2*e-1)
            for i, a in enumerate(u):
                for j, b in enumerate(v):
                    w[i+j] += a*b
            for k in range(2*e-2, e-1, -1):
                for j, c in enumerate(mod):
                    w[k-e+j] -= w[k]*c
            mul[x, y] = pack(w[:e])
    return add, mul

def experiment(q, unitary, p, mod):
    A, M = field(p, mod)
    s = len(A)
    neg = (A == 0).argmax(axis=1)
    bar = np.ones(s, dtype=np.int16)
    for _ in range(q):
        bar = M[bar, np.arange(s)]

    def dot(u, v):
        t = M[u, v]
        return A[A[t[..., 0], t[..., 1]], t[..., 2]]
    def cross(u, v):
        def minor(j, k):
            return A[M[u[..., j], v[..., k]], neg[M[u[..., k], v[..., j]]]]
        return np.stack([minor(1, 2), minor(2, 0), minor(0, 1)], axis=-1)
    def pivot(v):
        return v[np.arange(len(v)), (v != 0).argmax(axis=1)]
    def matmul(u, v):
        return np.stack([dot(u, v[:, None, :, j]) for j in range(3)], axis=-1)

    center = [c for c in range(1, s) if M[M[c, c], c] == 1
              and (not unitary or M[c, bar[c]] == 1)]
    # Select one lift of each projective matrix using its first column.
    canonical = M[center, :].min(axis=0) == np.arange(s)
    V = np.array(list(product(range(s), repeat=3)), dtype=np.int16)
    P = V[pivot(V) == 1]
    ids = np.arange(len(P))
    line_id = np.full((s, s, s), -1, dtype=np.int16)
    for c in range(1, s):
        line_id[tuple(M[c, P].T)] = ids
    target = dot(P, bar[P]) != 0 if unitary else np.ones(len(P), dtype=bool)

    def matrices():
        if unitary:
            # The first two columns are any orthonormal pair. The third is
            # uniquely determined by orthonormality and determinant one.
            U = V[dot(V, bar[V]) == 1]
            for u in U[canonical[pivot(U)]]:
                v = U[dot(bar[u], U) == 0]
                w = bar[cross(u, v)]
                yield np.stack([np.broadcast_to(u, v.shape), v, w], axis=-1)
        else:
            powers = s**np.arange(9)
            for start in range(0, s**9, 4096):
                z = np.arange(start, min(start+4096, s**9))
                b = ((z[:, None] // powers) % s).reshape(-1, 3, 3)
                det = dot(b[:, 0], cross(b[:, 1], b[:, 2]))
                yield b[(det == 1) & canonical[pivot(b[:, :, 0])]]

    order = irreducible = extra = jordan3 = total_fixed = 0
    for b in matrices():
        if not len(b):
            continue
        image = tuple(dot(b[:, None, i, :], P) for i in range(3))
        fixed = line_id[image] == ids
        f = fixed[:, target].sum(axis=1)
        has_line = fixed.any(axis=1)
        reducible_der = has_line & (f == 0)
        order += len(b)
        total_fixed += int(f.sum())
        irreducible += int((~has_line).sum())
        extra += int(reducible_der.sum())
        if reducible_der.any():
            r = b[reducible_der]
            is_j3 = np.zeros(len(r), dtype=bool)
            i = np.arange(3)
            for c in center:
                n = r.copy()
                n[:, i, i] = A[n[:, i, i], neg[c]]
                n2 = matmul(n, n)
                is_j3 |= n2.any(axis=(1, 2)) & ~matmul(n2, n).any(axis=(1, 2))
            jordan3 += int(is_j3.sum())

    sign = -1 if unitary else 1
    d, T = len(center), q*q + sign*q + 1
    assert order == q**3 * (q**3-sign) * (q*q-1) // d
    assert total_fixed == order  # Burnside: exactly one orbit on the target.
    D = irreducible + extra
    print("PSU" if unitary else "PSL", q, "degree", int(target.sum()),
          "|G|", order, "no eigenline", irreducible,
          "reducible derangements", extra, "of which scalar J3", jordan3,
          "D", D, "delta", Fraction(D, order), "325D-89|G|", 325*D-89*order,
          "predictions match", (
              Fraction(irreducible, order) == Fraction(T-d, 3*T)
              and Fraction(extra, order) == (Fraction(d, q*q) if unitary else 0)
              and jordan3 == extra), flush=True)

for q, p, mod in [(2, 2, [0]), (3, 3, [0]), (4, 2, [1, 1]), (5, 5, [0])]:
    experiment(q, False, p, mod)
for q, p, mod in [(3, 3, [1, 0]), (4, 2, [1, 1, 0, 0]), (5, 5, [2, 0])]:
    experiment(q, True, p, mod)
```
