```python
from collections import Counter
from functools import cache
from math import comb, factorial, prod
import numpy as np

Q = 48

def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, cap), 0, -1):
            for tail in partitions(n-i, i):
                yield (i,) + tail

def dominated(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1, len(lam)+1))

@cache
def rim(lam, r):
    L = len(lam)
    beads = tuple(x+L-1-i for i, x in enumerate(lam))
    out = []
    for i, x in enumerate(beads):
        y = x-r
        if y < 0 or y in beads:
            continue
        moved = sorted(beads[:i]+(y,)+beads[i+1:], reverse=True)
        nu = tuple(v for j, b in enumerate(moved) if (v := b-L+1+j) > 0)
        out.append((nu, (-1)**sum(y < b < x for b in beads)))
    return tuple(out)

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    return sum(sign*character(nu, rho[1:]) for nu, sign in rim(lam, rho[0]))

def run(mu):
    n = sum(mu)
    shapes = list(partitions(n, n))
    D = [lam for lam in shapes if dominated(lam, mu)]
    assert D[0] == mu
    M, R, fac = len(D), len(shapes), factorial(n)
    X = np.array([[character(lam, rho) for rho in shapes] for lam in D], dtype=object)
    sizes = []
    g = np.zeros((n+1, R), dtype=object)
    h = np.zeros((3, R), dtype=object)
    for j, rho in enumerate(shapes):
        m = Counter(rho)
        sizes.append(fac // prod(r**v * factorial(v) for r, v in m.items()))
        g[0, j] = 1
        for r in rho:
            g[r:, j] -= g[:-r, j].copy()
        h[:, j] = (1, m[1], comb(m[1]+1, 2)+m[2])
    Y = X * np.array(sizes, dtype=object)
    assert np.array_equal(Y @ X.T, fac*np.eye(M, dtype=object))

    diag = np.zeros((3, Q), dtype=object)
    diag[0, 0] = 1
    for i, row in enumerate(mu):
        for j in range(1, row+1):
            a = row-j
            b = 1+sum(x >= j for x in mu[i+1:])
            if b <= 2:
                diag[b:, a:] -= diag[:-b, :Q-a].copy()

    # J[b,d] is the Schur vector. V is its character transform;
    # U includes the numerator prod(1-q^r) of (2.1).
    J = np.zeros((3, Q, M), dtype=object)
    V = np.zeros((3, Q, R), dtype=object)
    U = np.zeros_like(V)
    for b in range(3):
        for d in range(Q):
            known_q = np.zeros(R, dtype=object)
            for a in range(1, min(n, d)+1):
                known_q += g[a]*V[b, d-a]
            known = known_q.copy()
            for c in range(1, b+1):
                known += h[c]*U[b-c, d]
            # The constant Gram matrix is I, so the lower coordinates
            # are determined by orthogonality to every strictly lower Schur.
            numer = -(Y[1:] @ known)
            assert all(x % fac == 0 for x in numer)
            J[b, d, 1:] = numer // fac
            J[b, d, 0] = diag[b, d]
            V[b, d] = J[b, d] @ X
            U[b, d] = V[b, d]+known_q
            assert not np.any(Y[1:] @ (V[b, d]+known))

    A = sum(comb(r, 2) for r in mu)
    assert not np.any(J[:, A+1:])
    F = np.zeros_like(J)
    for shift in range(Q):
        F[:, shift:] += comb(n-1+shift, n-1)*J[:, :Q-shift]

    if mu == (5,5,2,2):
        j = D.index((5,3,3,3))
        assert (F[0,3,j], F[1,1,j]) == (1,-1)
        for k, d in [(2,4),(2,5),(3,6),(3,7),(3,8),(16,47)]:
            parts = tuple(F[i,d-i*k,j] for i in range(3))
            print("priority", mu, D[j], k, d, parts, "=", sum(parts))

    stats, examples, by_k = Counter(), {}, {}
    for k in range(2, 17):
        sk = Counter()
        for d in range(2*k, 3*k):
            for j, lam in enumerate(D):
                a, b, c = (F[i,d-i*k,j] for i in range(3))
                v = a+b+c
                key = "negative" if v < 0 else "positive" if v > 0 else "zero"
                stats[key] += 1
                sk[key] += 1
                record = (mu, lam, k, d, (a,b,c), v)
                for label, condition in [
                    ("negative", v < 0),
                    ("nontrivial_zero", v == 0 and (a != 0 or b != 0 or c != 0)),
                    ("zero_with_F2", v == 0 and c != 0),
                    ("negative_without_F2", a+b < 0),
                    ("rescued_to_positive", a+b < 0 and v > 0),
                    ("F2_lowers_positive_to_zero", a+b > 0 and v == 0),
                ]:
                    if condition:
                        if label != "negative":
                            stats[label] += 1
                        examples.setdefault(label, record)
        by_k[k] = (sk["positive"], sk["zero"], sk["negative"])
    assert sum(stats[key] for key in ("positive","zero","negative")) == M*135
    print("shape", mu, "dominated", M, "counts", dict(stats))
    print("examples", examples)
    print("by k (positive, zero, negative)", by_k)
    return stats

total = Counter()
for mu in [(5,5,2,2), (6,5,2,2), (6,5,3,2)]:
    total.update(run(mu))
print("total", dict(total))
```
