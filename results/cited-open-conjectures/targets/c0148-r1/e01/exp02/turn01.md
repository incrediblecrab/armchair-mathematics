```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations
from math import comb, factorial, prod

import numpy as np
import sympy as sp

n = 8
x = sp.Symbol("x")

def partitions(total, cap):
    if not total:
        yield ()
    for d in range(min(total, cap), 0, -1):
        for rest in partitions(total - d, d):
            yield (d,) + rest

P = list(partitions(n, n))
N = len(P)

@cache
def pmon(rho, weight):
    """Coefficient of x^weight in p_rho."""
    if not rho:
        return int(not any(weight))
    d = rho[0]
    return sum(pmon(rho[1:], weight[:i] + (v-d,) + weight[i+1:])
               for i, v in enumerate(weight) if v >= d)

@cache
def character(beta, rho):
    if not rho:
        return int(beta == tuple(reversed(range(n))))
    ans = 0
    for i, v in enumerate(beta):
        w = v - rho[0]
        if w >= 0 and w not in beta:
            nxt = tuple(sorted(beta[:i] + beta[i+1:] + (w,), reverse=True))
            ans += (-1)**sum(w < z < v for z in beta) * character(nxt, rho[1:])
    return ans

def beta(lam):
    return tuple(n-1-i+v for i, v in enumerate(lam + (0,)*(n-len(lam))))

scale = factorial(n)
M = sp.Matrix([[pmon(rho, tau) for rho in P] for tau in P])
V = scale * M.inv()
assert all(v.is_Integer for v in V)
V = np.array([[int(v) for v in row] for row in V.tolist()], dtype=object)
X = np.array([[character(beta(lam), rho) for rho in P] for lam in P], dtype=object)
z = [prod(d**v * factorial(v) for d, v in Counter(rho).items()) for rho in P]
assert np.array_equal(X.T @ X, np.diag(z))

# Standardize ties in reading order. A standard filling represents content
# tau exactly when its inverse descents are among the partial sums of tau.
perm = np.array(list(permutations(range(n))), dtype=np.int16)
pos = perm.argsort(axis=1)
ides = (pos[:, :-1] > pos[:, 1:]) @ (1 << np.arange(n-1))
masks = []
for tau in P:
    cuts = sum(1 << (d-1) for d in accumulate(tau[:-1]))
    mask = (ides & ~cuts) == 0
    assert mask.sum() == scale // prod(factorial(d) for d in tau)
    masks.append(mask)

def schur_numerator(mu):
    R = sum(i*v for i, v in enumerate(mu))
    D = sum(comb(v, 2) for v in mu)
    B = R+n
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    idx = {c:u for u,c in enumerate(cells)}
    maj = np.zeros(len(perm), dtype=np.int16)
    inv = maj.copy()
    for u, (i,j) in enumerate(cells):
        a = perm[:,u]
        south = perm[:,idx[i-1,j]] if i else n
        if i:
            maj += (a > south) * (1 + sum(v > j for v in mu[i+1:]))
        for jj in range(j+1, mu[i]):
            b = perm[:,idx[i,jj]]
            inv += (a > b) ^ (a > south) ^ (b > south)
    assert maj.min() == inv.min() == 0 and maj.max() == R and inv.max() == D

    # Equation (2.3), with the t reversal and shift of (2.4).
    key = inv*(R+1) + R-maj
    H = np.array([np.bincount(key[mask], minlength=(D+1)*(R+1))
                  for mask in masks], dtype=object)
    T = (V @ H).reshape(N, D+1, R+1)
    U = np.zeros((N, D+1, B+1), dtype=object)
    U[:,:,:R+1] = T
    for i, rho in enumerate(P):
        for d in rho:
            U[i,:,d:] -= U[i,:,:-d].copy()
    S = (X @ U.reshape(N, -1)).reshape(N, D+1, B+1)
    assert not np.any(S % scale)
    C = S // scale

    # Independent checks: the monic leading coefficient (1.1), and t=q.
    diag = np.zeros((D+1, B+1), dtype=object)
    diag[0,0] = 1
    for i,j in cells:
        a = mu[i]-1-j
        l = 1 + sum(v > j for v in mu[i+1:])
        diag[a:,l:] -= diag[:D+1-a,:B+1-l].copy()
    assert np.array_equal(C[P.index(mu)], diag)
    for i, lam in enumerate(P):
        if lam != mu:
            at_diag = np.zeros(D+B+1, dtype=object)
            for a in range(D+1):
                at_diag[a:a+B+1] += C[i,a,:]
            assert not np.any(at_diag)
    return C, D, B

falling = [[1]]
for i in range(7):
    f = falling[-1]
    g = [0]*(len(f)+1)
    for j,v in enumerate(f):
        g[j] -= i*v
        g[j+1] += v
    falling.append(g)

@cache
def isolate(coefs):
    p = sp.Poly.from_list(list(reversed(coefs)), x, domain=sp.ZZ)
    return tuple(p.intervals(inf=0, eps=sp.Rational(1,4))) if p.degree() > 0 else ()

for mu in [(3,3,2), (4,3,1)]:
    C, D, B = schur_numerator(mu)
    m0 = D+1
    hs = [(h,s) for h in range(1,B+1) for s in range(3)]
    samples = []
    for m in range(m0, m0+9):
        A = np.zeros((N, B*m+D+1), dtype=object)
        for b in range(B+1):
            start = (B-b)*m
            A[:,start:start+D+1] += C[:,:,b]
        for _ in range(n):
            A = A.cumsum(axis=1)
        assert not np.any(A[:,-n:])
        samples.append(A[:,[h*m+s for h,s in hs]])

    stats = Counter()
    degrees = Counter()
    first_bad = None
    for i, lam in enumerate(P):
        for j, (h,s) in enumerate(hs):
            vals = [int(y[i,j]) for y in samples]
            delta = []
            for _ in range(8):
                delta.append(vals[0])
                vals = [b-a for a,b in zip(vals, vals[1:])]
            assert vals == [0]  # ninth sample, not used to interpolate
            stats["tested"] += 1
            if not any(delta):
                stats["identically_zero"] += 1
                continue
            degrees[max(r for r,v in enumerate(delta) if v)] += 1
            if min(delta) >= 0:
                stats["nonzero_with_nonnegative_Newton_coefficients"] += 1
            if delta[0] > 0:
                stats["positive_at_first_m"] += 1

            # 7! times the polynomial in x=m-m0, in ordinary powers.
            coefs = [0]*8
            for r, v in enumerate(delta):
                w = v * (factorial(7)//factorial(r))
                for k, f in enumerate(falling[r]):
                    coefs[k] += w*f
            roots = isolate(tuple(coefs))
            if any(hi > 0 for (lo,hi), mult in roots):
                stats["nonzero_with_positive_real_root"] += 1
            # One integer on each populated side of every isolated root,
            # including exact integer roots and the unbounded final interval.
            probes = {0,1}
            for (lo,hi), mult in roots:
                probes.update(range(max(0,int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
            for u in sorted(probes):
                v = sum(d*comb(u,r) for r,d in enumerate(delta))
                if v < 0:
                    stats["negative_somewhere_on_integer_domain"] += 1
                    m = m0+u
                    degree = h*m+s
                    direct = sum(int(C[i,a,b])*comb(degree-(B-b)*m-a+7,7)
                                 for a in range(D+1) for b in range(B+1)
                                 if degree >= (B-b)*m+a)
                    assert direct == v
                    if first_bad is None:
                        first_bad = (lam,m,h,s,degree,v,C[i].T.tolist())
                    break
            if lam == (2,2,2,1,1) and (h,s) == (B//2,1):
                print("example (mu,lambda,h,s,m0,Newton coefficients):",
                      mu,lam,h,s,m0,delta)
    print("mu,D,B:",mu,D,B, "counts:",dict(stats),
          "nonzero degrees:",dict(sorted(degrees.items())))
    print("first negative (lambda,m,h,s,degree,value,A_b in ascending q order):", first_bad)
```
