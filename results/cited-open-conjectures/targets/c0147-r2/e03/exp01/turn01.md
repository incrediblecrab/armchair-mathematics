```python
from collections import Counter
from functools import cache
from math import factorial, prod
import numpy as np

def partitions(n, cap):
    if n == 0:
        yield ()
    for r in range(min(n, cap), 0, -1):
        for rest in partitions(n-r, r):
            yield (r,) + rest

@cache
def chi(lam, rho):
    # Murnaghan–Nakayama: moving a bead past h beads has sign (-1)^h.
    if not rho:
        return int(not lam)
    r, rest = rho[0], rho[1:]
    L = len(lam)
    beta = tuple(x + L-1-i for i, x in enumerate(lam))
    value = 0
    for i, b in enumerate(beta):
        t = b-r
        if t < 0 or t in beta:
            continue
        moved = sorted(beta[:i] + (t,) + beta[i+1:], reverse=True)
        nu = tuple(x for j, c in enumerate(moved) if (x := c-(L-1-j)) > 0)
        value += (-1)**sum(t < c < b for c in beta) * chi(nu, rest)
    return value

def weight_series(rho, k, h):
    a = [1] + [0]*h
    for r in rho:
        for d in range(h, r-1, -1):
            a[d] -= a[d-r]
        s = k*r
        for d in range(s, h+1):
            a[d] += a[d-s]
    return a

def times_binomial(a, s):
    b = a + [0]*s
    for i, x in enumerate(a):
        b[i+s] -= x
    return b

def divide_binomial(a, s):
    b = a.copy()
    for i in range(s, len(b)):
        b[i] += b[i-s]
    assert len(b) > s and not any(b[-s:])
    return b[:-s]

def cleared_weight(common, rho, k):
    # prod_{j=1}^n (1-q^(kj)) is divisible by prod_{r in rho} (1-q^(kr)):
    # in consecutive disjoint blocks of lengths r, choose a multiple of r.
    a = common
    for r in rho:
        a = divide_binomial(a, k*r)
    for r in rho:
        a = times_binomial(a, r)
    return np.array(a, dtype=object)

def test(mu):
    n = sum(mu)
    shapes = list(partitions(n, n))
    targets = [mu] + [v for v in shapes if v != mu and
                      all(sum(v[:i]) <= sum(mu[:i]) for i in range(1, n+1))]
    m = len(targets)
    scale = factorial(n)
    z = [prod(r**a * factorial(a) for r, a in Counter(v).items()) for v in shapes]
    C = np.array([[chi(lam, rho) for rho in shapes] for lam in targets], dtype=object)
    Cw = C * np.array([scale//x for x in z], dtype=object)
    assert np.array_equal(Cw @ C.T, scale*np.eye(m, dtype=object))

    for k in (3, 4, 5):
        G = np.array([1], dtype=object)
        for i, row in enumerate(mu):
            for j in range(1, row+1):
                e = row-j + k*(1 + sum(x >= j for x in mu[i+1:]))
                G = np.convolve(G, np.ones(e, dtype=object))
        D = len(G)-1
        h = D//2
        assert D == 2*(17*k-2 if n == 12 else 16*k)

        weights = np.array([weight_series(rho, k, h) for rho in shapes], dtype=object)
        H = [(Cw[1:] * weights[:, d]) @ C.T for d in range(h+1)]
        P = np.zeros((h+1, m), dtype=object)
        P[0, 0] = 1
        for d in range(1, h+1):
            rhs = -sum(H[j] @ P[d-j] for j in range(1, d+1))
            assert not np.any(rhs % scale)
            P[d, 1:] = rhs // scale

        F = []
        for p in P.T:
            half = np.convolve(G[:h+1], p)[:h+1].tolist()
            F.append(half + half[-2::-1])
        F = np.array(F, dtype=object)
        assert np.array_equal(F[0], G)

        # Certify the reflected polynomials in all degrees, not just modulo q^(h+1).
        # F_mu=G and every lower Schur orthogonality residual must vanish identically.
        common = [1]
        for j in range(1, n+1):
            common = times_binomial(common, k*j)
        V = np.array([np.convolve(cleared_weight(common, rho, k), row)
                      for rho, row in zip(shapes, C.T @ F)], dtype=object)
        assert not np.any(Cw[1:] @ V)

        zero_targets = []
        holes = 0
        for lam, row in zip(targets, F):
            support = [d for d, a in enumerate(row) if a]
            if support:
                holes += support[-1]-support[0]+1-len(support)
            else:
                zero_targets.append(lam)
        negatives = np.argwhere(F < 0)
        hook = (mu[0],) + (1,)*(n-mu[0])
        print(dict(mu=mu, k=k, D=D, targets=m, triangular_zeros=len(shapes)-m,
                   zero_targets=zero_targets, positive_entries=int(np.sum(F > 0)),
                   entries=int(F.size), internal_zeros=holes, negatives=len(negatives),
                   hook=hook, hook_center=int(F[targets.index(hook), h]),
                   full_orthogonality_residual="zero"), flush=True)
        if len(negatives):
            i, d = map(int, negatives[0])
            print("CANDIDATE (mu,lambda,k,d,value):",
                  (mu, targets[i], k, d, int(F[i, d])), flush=True)

for mu in ((3,3,2,2,1,1), (4,3,3,2,1)):
    test(mu)
```
