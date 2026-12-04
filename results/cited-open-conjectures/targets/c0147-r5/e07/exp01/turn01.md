```python
from functools import cache
from math import comb, factorial, prod
from collections import Counter
import numpy as np
import sympy as sp

def partitions(n, cap):
    if n == 0:
        yield ()
    for h in range(min(n, cap), 0, -1):
        for rest in partitions(n-h, h):
            yield (h,) + rest

@cache
def strips(lam, h):
    L = len(lam)
    beta = tuple(v+L-1-i for i, v in enumerate(lam))
    out = []
    for i, b in enumerate(beta):
        c = b-h
        if c < 0 or c in beta:
            continue
        leg = sum(c < u < b for u in beta)
        new = sorted(beta[:i]+(c,)+beta[i+1:], reverse=True)
        nu = tuple(u-L+1+j for j, u in enumerate(new) if u-L+1+j)
        out.append((nu, (-1)**leg))
    return out

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    return sum(s * character(nu, rho[1:]) for nu, s in strips(lam, rho[0]))

def gram_matrices(n, labels, classes):
    # |[q^j] prod(1-q^h)| <= binom(n,j), by counting stable subsets.
    # Character orthogonality and Cauchy-Schwarz give the same bound
    # for Gram entries; the derivative costs at most an extra factor n.
    bound = n*comb(n, n//2)
    p = int(sp.nextprime(2*bound+1))
    assert len(classes)*(p-1)**2 < 2**63
    chi = np.array([[character(a, rho) % p for rho in classes]
                    for a in labels], dtype=np.int64)
    weights, ones = [], []
    for rho in classes:
        m = Counter(rho)
        z = prod(h**v * factorial(v) for h, v in m.items())
        w = [1]+[0]*n
        for h in rho:
            for j in range(n, h-1, -1):
                w[j] -= w[j-h]
        weights.append([v*pow(z, -1, p) % p for v in w])
        ones.append(m[1])
    W = np.array(weights, dtype=np.int64).T
    ones = np.array(ones, dtype=np.int64)
    def lift(w):
        a = ((chi*w % p) @ chi.T) % p
        a[a > p//2] -= p
        return a
    M = [lift(w) for w in W]
    D = [lift(w*ones % p) for w in W]
    assert np.array_equal(M[0], np.eye(len(labels), dtype=np.int64))
    for j in range(n+1):
        assert np.max(np.abs(M[j])) <= comb(n, j)
        assert np.max(np.abs(D[j])) <= n*comb(n, j)
    return M, D, bound

def slices(mu, labels, classes, A):
    n, L = sum(mu), len(labels)
    M, D, bound = gram_matrices(n, labels, classes)
    def packed(v):
        if max(map(abs, v))*bound*L < 2**61:
            return np.asarray(v, dtype=np.int64)
        return np.asarray(v, dtype=object)
    top1 = Counter()
    for i, w in enumerate(mu):
        above = mu[i+1] if i+1 < len(mu) else 0
        top1.update(range(w-above))
    X, Y = [], []
    for d in range(A+n+1):
        x = np.zeros(L, dtype=object)
        y = np.zeros(L, dtype=object)
        for j in range(1, min(n, d)+1):
            x -= M[j] @ X[d-j]
            y -= M[j] @ Y[d-j]
            y -= D[j] @ X[d-j]
        x[0] = int(d == 0)
        x = packed(x)
        y -= D[0] @ x
        y[0] = -top1[d]
        X.append(x)
        Y.append(packed(y))
        if d > A:
            # Checking n consecutive zero vectors certifies termination:
            # both Gram matrix polynomials have q-degree at most n.
            assert not np.any(X[-1]) and not np.any(Y[-1])
    return np.array(X[:A+1], dtype=object).T, np.array(Y[:A+1], dtype=object).T

def shifted_product(slope, offset, n):
    # (n-1)! binom(slope*x + offset + n-1, n-1), ascending powers.
    a = [1]
    for j in range(1, n):
        b = [0]*(len(a)+1)
        for i, v in enumerate(a):
            b[i] += (offset+j)*v
            b[i+1] += slope*v
        a = b
    return a

def kernel(u, n, A):
    return [comb(u-i+n-1, n-1) if i <= u else 0 for i in range(A+1)]

def run(mu, tall_only=False):
    n = sum(mu)
    A = sum(comb(w, 2) for w in mu)
    classes = list(partitions(n, n))
    labels = [a for a in classes if all(sum(a[:j]) <= sum(mu[:j])
                                        for j in range(1, len(mu)+1))]
    assert labels[0] == mu
    print("SOURCE", mu, "A", A, "Gram dimension", len(labels), flush=True)
    X, Y = slices(mu, labels, classes, A)
    assert min(map(int, X.flat)) >= 0
    B0 = np.array([kernel(2*r+1, n, A) for r in range(A+1)], dtype=object).T
    B1 = np.array([kernel(r, n, A) for r in range(A+1)], dtype=object).T
    G0, G1 = X @ B0, Y @ B1
    H = G0+G1
    # k=1: P_mu=s_mu, and the normalized top coefficient is a hook product.
    for i, a in enumerate(labels):
        assert H[i, 0] == (n-len(set(mu)) if a == mu else 0)
    T0 = np.array([shifted_product(2, 2*A+1-i, n) for i in range(A+1)], dtype=object)
    T1 = np.array([shifted_product(1, A-i, n) for i in range(A+1)], dtype=object)
    tails = X @ T0 + Y @ T1
    targets = [i for i, a in enumerate(labels) if not tall_only or len(a) >= 6]
    counts, tail_counts = Counter(), Counter()
    tight = cancel = latest = None
    t = sp.Symbol("t")
    for i in targets:
        a = labels[i]
        first = None
        for r in range(A):
            g, b, h = (int(U[i, r]) for U in (G0, G1, H))
            counts["positive" if h > 0 else "negative" if h < 0 else "zero"] += 1
            if h < 0:
                print("NEGATIVE", mu, a, "r,k,d,G0,G1,H", r,r+1,2*r+1,g,b,h, flush=True)
            if h > 0 and first is None:
                first = r
            if h == 0 and g > 0 and (cancel is None or g > cancel[0]):
                cancel = (g, a, r, b)
            if 0 < h < g and (tight is None or h*tight[1] < tight[0]*g):
                tight = (h, g, a, r, b)
        if first is not None and (latest is None or first > latest[0]):
            latest = (first, a, int(H[i, first]))
        c = list(map(int, tails[i]))
        assert c[0] == factorial(n-1)*H[i, A]
        if all(v == 0 for v in c):
            tail_counts["identically zero"] += 1
        elif min(c) >= 0:
            # Descartes: no strictly positive real root; check x=0 separately.
            tail_counts["no positive real roots, nonnegative coefficients"] += 1
        else:
            P = sp.Poly.from_list(c[::-1], gens=t)
            intervals = P.intervals(inf=0, eps=sp.Rational(1, 3))
            probes = {0, 1}
            for (lo, hi), mult in intervals:
                probes.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
            for x in sorted(probes):
                if P.eval(x) < 0:
                    r = A+x
                    print("NEGATIVE TAIL", mu,a,"r,k,d,H",r,r+1,2*r+1,
                          P.eval(x)/factorial(n-1), flush=True)
            tail_counts["Sturm-isolated"] += 1
    print("targets", len(targets), "finite H", dict(counts), "tails", dict(tail_counts))
    print("largest exact cancellation (G0,target,r,G1)", cancel)
    print("tightest positive (H,G0,target,r,G1)", tight)
    print("latest first positive (r,target,H)", latest)
    print("minimum H(A)", min(int(H[i,A]) for i in targets), flush=True)
    character.cache_clear()
    strips.cache_clear()

run((6,4,3,1), tall_only=True)
run((5,4,3,2,1))
run((6,5,4,3,2,1))
```
