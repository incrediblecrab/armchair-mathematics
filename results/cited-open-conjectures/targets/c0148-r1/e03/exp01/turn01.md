```python
from collections import Counter
from functools import cache
from math import comb, factorial, gcd, lcm, prod
import numpy as np

mu = (4, 3, 2)
n = sum(mu)
hooks = [(w-j-1, 1+sum(v > j for v in mu[i+1:]))
         for i, w in enumerate(mu) for j in range(w)]
D, B = map(sum, zip(*hooks))
assert (n, D, B) == (9, 10, 16)

def partitions(s, cap):
    if not s:
        yield ()
    for v in range(1, min(s, cap)+1):
        for rest in partitions(s-v, v):
            yield (v,) + rest

def dominated(lam, nu):
    return all(sum(lam[:i]) <= sum(nu[:i]) for i in range(1, n+1))

parts = sorted(partitions(n, n))
ideal = [lam for lam in parts if dominated(lam, mu)]
assert len(parts) == 30 and ideal[-1] == mu

# s_lambda = sum_rho chi(lambda,rho) p_rho/z_rho.
# Removing a rim hook moves a beta number down by r; crossed beads give its sign.
empty = tuple(range(n-1, -1, -1))
def beta(lam):
    return tuple(a+b for a, b in zip(lam+(0,)*(n-len(lam)), empty))

@cache
def chi(beads, rho):
    if not rho:
        return int(beads == empty)
    ans = 0
    for i, b in enumerate(beads):
        t = b-rho[0]
        if t < 0 or t in beads:
            continue
        moved = tuple(sorted(beads[:i]+beads[i+1:]+(t,), reverse=True))
        ans += (-1)**sum(t < x < b for x in beads) * chi(moved, rho[1:])
    return ans

X = np.array([[chi(beta(lam), rho) for rho in parts] for lam in ideal], dtype=object)
z = [prod(r**k * factorial(k) for r, k in Counter(rho).items()) for rho in parts]
K = len(ideal)
assert np.array_equal((X * [factorial(n)//v for v in z]) @ X.T,
                      factorial(n)*np.eye(K, dtype=object))

def primitive(row):
    g = gcd(*row)
    return [a//g for a in row] if g > 1 else row

@cache
def denominators(t):
    ds = [v*prod(t**r-1 for r in rho) for v, rho in zip(z, parts)]
    scale = lcm(*ds)
    return [scale//d for d in ds]

@cache
def numerators(q):
    return [prod(q**r-1 for r in rho) for rho in parts]

def grid_point(q, t):
    w = [a*b for a, b in zip(numerators(q), denominators(t))]
    G = (X*w) @ X.T                 # common positive multiple of (2.1)
    A = [primitive(row.tolist()) for row in G[:-1]]
    # Fraction-free Gram-Schmidt: replace each lower orthogonality constraint
    # by its residual after projection against the pivot. Schurs are monic
    # unitriangular over monomials, so the final monic residual is P_mu.
    for i in range(K-1):
        p = A[i][i]
        assert p != 0
        for j in range(i+1, K-1):
            c = A[j][i]
            if c:
                g = gcd(p, c)
                u, v = p//g, c//g
                A[j][i:] = [0] + primitive([
                    u*x-v*y for x, y in zip(A[j][i+1:], A[i][i+1:])])
    J = [0]*(K-1) + [prod(1-q**a*t**b for a, b in hooks)]
    for i in reversed(range(K-1)):
        J[i], rem = divmod(-sum(A[i][j]*J[j] for j in range(i+1, K)), A[i][i])
        assert rem == 0
    assert not np.any(G[:-1] @ np.array(J, dtype=object))
    return J

def interpolate(vals):
    # Consecutive nodes 2,3,...; convert the Newton expansion to monomials.
    out = np.zeros_like(vals)
    basis = [1]
    for k in range(len(out)):
        den = factorial(k)
        assert not np.any(vals[0] % den)
        v = vals[0] // den
        for a, b in enumerate(basis):
            out[a] += b*v
        vals = vals[1:] - vals[:-1]
        basis = [x-(2+k)*y for x, y in zip([0]+basis, basis+[0])]
    return out

grid = np.array([[grid_point(q, t) for t in range(2, B+3)]
                 for q in range(2, D+3)], dtype=object)
Cideal = interpolate(interpolate(grid.swapaxes(0, 1)).swapaxes(0, 1))
assert np.array_equal(Cideal, (-1)**n * Cideal[::-1, ::-1])
Vq = np.array([[q**a for a in range(D+1)] for q in range(2, D+3)], dtype=object)
Vt = np.array([[t**b for b in range(B+1)] for t in range(2, B+3)], dtype=object)
assert all(np.array_equal(Vq @ Cideal[:, :, j] @ Vt.T, grid[:, :, j]) for j in range(K))
C = np.zeros((D+1, B+1, len(parts)), dtype=object)
for j, lam in enumerate(ideal):
    C[:, :, parts.index(lam)] = Cideal[:, :, j]

# Vanishing of every Taylor term of total degree <9 at (1,1) proves
# divisibility along t=q^(-m) for every m, not just for the sample points.
for r in range(n):
    for s in range(n-r):
        assert not np.any(sum(comb(a, r)*comb(b, s)*C[a, b]
                              for a in range(r, D+1) for b in range(s, B+1)))

def quotient(m):
    num = np.zeros((B*m+D+1, len(parts)), dtype=object)
    for b in range(B+1):
        start = (B-b)*m
        num[start:start+D+1] += C[:, b]
    for _ in range(n):
        tmp = -np.cumsum(num, axis=0)   # divide by q-1, not 1-q
        assert not np.any(tmp[-1])
        num = tmp[:-1]
    return num

Q = {}
print("grid points:", (D+1)*(B+1), "dominance ideal:", K, "all shapes:", len(parts))
print("m, nonzero Schur polynomials, positive scalar coefficients, negative scalar coefficients")
for m in range(1, D+n+1):
    Q[m] = f = quotient(m)
    supported = [j for j in range(len(parts)) if np.any(f[:, j])]
    neg = np.argwhere(f < 0)
    if m <= D or len(neg):
        print(m, len(supported), np.count_nonzero(f > 0), len(neg))
    for d, j in neg[:3]:
        print("ACTUAL NEGATIVE: m,lambda,d,value =", m, parts[j], int(d), f[d, j])
    if m == 1:
        maxima = [j for j in supported if not any(
            j != k and dominated(parts[j], parts[k]) for k in supported)]
        for j in maxima:
            ds = np.flatnonzero(f[:, j])
            print("m=1 maximal support: lambda, first degree, consecutive coefficients =",
                  parts[j], int(ds[0]), f[ds[0]:ds[-1]+1, j].tolist())
        print("m=1 leading shape identically zero:", not np.any(f[:, parts.index(mu)]))

# For d=hm+s, each term of [q^d] is
# (-1)^9 c_ab binom(u+8,8), u=(h-B+b)m+s-a >= 0.
# For m>D its inclusion is fixed for fixed s<D, and throughout the
# quadrant s=D+i, m=D+i+j+1. Thus degree <=8 suffices in both tests.
zero = np.zeros(len(parts), dtype=object)
def at(m, h, s):
    d = h*m+s
    return Q[m][d] if d < len(Q[m]) else zero

stats = {}
bad_differences = []
def tally(kind, vec, where):
    pos, neg = np.count_nonzero(vec > 0), np.count_nonzero(vec < 0)
    v = stats.setdefault(kind, [0, 0, 0])
    v[0] += int(pos)
    v[1] += len(vec)-int(pos)-int(neg)
    v[2] += int(neg)
    if neg and len(bad_differences) < 6:
        j = np.flatnonzero(vec < 0)[0]
        bad_differences.append((kind, where, parts[j], vec[j]))

for h in range(B+1):
    for s in range(D):
        diff = np.array([at(m, h, s) for m in range(D+1, D+n+1)], dtype=object)
        for r in range(n):
            tally("fixed s", diff[0], (h, s, r))
            diff = diff[1:]-diff[:-1]
    for r in range(n):
        for t in range(n-r):
            v = sum((-1)**(r+t-i-j)*comb(r, i)*comb(t, j)*at(D+1+i+j, h, D+i)
                    for i in range(r+1) for j in range(t+1))
            tally("quadrant", v, (h, r, t))
            if h == 0:
                tally("quadrant h=0 subset", v, (h, r, t))

print("Newton coefficients [positive, zero, negative]:", stats)
print("negative differences (not counterexamples):", bad_differences)
print("all-m Schur positivity certified for mu=(4,3,2):",
      not bad_differences and all(not np.any(Q[m] < 0) for m in range(1, D+1)))
```
