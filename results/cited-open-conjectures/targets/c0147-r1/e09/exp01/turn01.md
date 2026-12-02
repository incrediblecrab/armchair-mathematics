```python
from collections import Counter
from functools import cache
from itertools import accumulate, islice, permutations
from math import comb, factorial, prod
import numpy as np
import sympy as sp

mu = (4, 3, 2)
n = sum(mu)
fac = factorial(n)

def partitions(s, cap):
    if not s:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for b in partitions(s-a, a):
            yield (a,) + b

parts = list(partitions(n, n))
h = len(parts)
dom = [a for a, lam in enumerate(parts)
       if all(v <= sum(mu[:j]) for j, v in enumerate(accumulate(lam), 1))]
target = parts.index(mu)

# (2.3): enumerate standard fillings once. A monomial of weight alpha
# admits exactly those standardizations with inverse descents at its cuts.
cells = [(r, c) for r in reversed(range(len(mu))) for c in range(mu[r])]
idx = {cell: a for a, cell in enumerate(cells)}
triples, south, hooks = [], [], []
for a, (r, c) in enumerate(cells):
    b = idx.get((r-1, c), -1)
    leg1 = 1 + sum(c < w for w in mu[r+1:])
    hooks.append((mu[r]-c-1, leg1))
    if b >= 0:
        south.append((a, b, leg1))
    triples.extend((a, idx[r, e], b) for e in range(c+1, mu[r]))

hist = np.zeros((256, 11, 8), dtype=np.int64)
it = permutations(range(n))
while batch := list(islice(it, 20160)):
    p = np.array(batch, dtype=np.int16)
    pos = np.argsort(p, axis=1)
    mask = (pos[:, :-1] > pos[:, 1:]).astype(np.int32) @ (1 << np.arange(8))
    inv = np.zeros(len(p), dtype=np.int32)
    maj = np.zeros_like(inv)
    for a, b, c in triples:
        odd = p[:, a] > p[:, b]
        if c >= 0:
            odd ^= (p[:, a] > p[:, c]) ^ (p[:, b] > p[:, c])
        inv += odd
    for a, b, weight in south:
        maj += weight * (p[:, a] > p[:, b])
    hist += np.bincount((mask*11+inv)*8+maj, minlength=hist.size).reshape(hist.shape)
assert int(hist.sum()) == fac
for b in range(8):
    for mask in range(256):
        if mask & (1 << b):
            hist[mask] += hist[mask ^ (1 << b)]
cuts = [sum(1 << (u-1) for u in accumulate(lam[:-1])) for lam in parts]
H = hist[cuts].astype(object)

# A[alpha,rho] = [m_alpha]p_rho; X[lambda,rho] = [s_lambda]p_rho.
@cache
def allocate(rho, caps):
    if not rho:
        return int(not any(caps))
    v = rho[0]
    return sum(allocate(rho[1:], tuple(sorted(caps[:b] + (w-v,) + caps[b+1:],
                                              reverse=True)))
               for b, w in enumerate(caps) if w >= v)

@cache
def character(beta, rho):
    if not rho:
        return 1
    ans = 0
    for a, b in enumerate(beta):
        c = b-rho[0]
        if c >= 0 and c not in beta:
            sign = (-1)**sum(c < v < b for v in beta)
            new = tuple(sorted(beta[:a] + (c,) + beta[a+1:], reverse=True))
            ans += sign * character(new, rho[1:])
    return ans

def beta(lam):
    return tuple(n-1-j+v for j, v in enumerate(lam+(0,)*(n-len(lam))))

A = sp.Matrix([[allocate(rho, lam) for rho in parts] for lam in parts])
V = fac * A.inv()
assert all(x.is_Integer for x in V)
V = np.array([[int(x) for x in row] for row in V.tolist()], dtype=object)
X = np.array([[character(beta(lam), rho) for rho in parts] for lam in parts],
             dtype=object)
z = [prod(r**m * factorial(m) for r, m in Counter(rho).items()) for rho in parts]
assert np.array_equal(X.T @ X, np.diag(z))

# (2.4): t^7 reverses the maj axis; X(1-t) multiplies p_rho by
# product(1-t^r). Temporary power-sum coefficients are scaled by 9!.
P = (V @ H[:, :, ::-1].reshape(h, -1)).reshape(h, 11, 8)
T = np.zeros((h, 11, 17), dtype=object)
T[:, :, :8] = P
for a, rho in enumerate(parts):
    for r in rho:
        T[a, :, r:] -= T[a, :, :-r].copy()
N = (X @ T.reshape(h, -1)).reshape(h, 11, 17)
assert not np.any(N % fac)
N = N // fac

# Verify the entire bivariate answer independently against the defining
# triangularity, normalization (1.1), and orthogonality (2.1).
diag = np.zeros((11, 17), dtype=object)
diag[0, 0] = 1
for a, b in hooks:
    diag[a:, b:] -= diag[:11-a, :17-b].copy()
assert np.array_equal(N[target], diag)
assert not any(np.any(N[a]) for a in range(h) if a not in dom)
assert np.array_equal(N, -N[:, ::-1, ::-1])

# Clear denominators of <J,s_nu> by 9! * product_{v=1}^9(1-t^v).
L = [1] + [0]*45
for r in range(1, n+1):
    for j in range(45, r-1, -1):
        L[j] -= L[j-r]
W = (X.T @ N.reshape(h, -1)).reshape(h, 11, 17)
G = np.zeros((h, 20, 53), dtype=object)
for a, rho in enumerate(parts):
    quotient = L.copy()
    U = np.zeros((20, 17), dtype=object)
    U[:11] = W[a]
    for r in rho:
        U[r:] -= U[:-r].copy()
        for j in range(r, 46):
            quotient[j] += quotient[j-r]
    assert not any(quotient[37:])
    for j, v in enumerate(quotient[:37]):
        if v:
            G[a, :, j:j+17] += (fac//z[a])*v*U
proper = [a for a in dom if a != target]
assert not np.any(X[proper] @ G.reshape(h, -1))
print("Verified (1.1), (2.1) as polynomial identities; dominated targets:", len(dom))

def dif1(vals):
    while vals:
        yield vals[0]
        vals = [b-a for a, b in zip(vals, vals[1:])]

def dif2(f):
    # Delta_x^a Delta_y^b at (0,0), for a+b <= 8.
    rows = [list(dif1([f(x, y) for y in range(9-x)])) for x in range(9)]
    for b in range(9):
        for a, v in enumerate(dif1([rows[x][b] for x in range(9-b)])):
            yield (a, b), v

counts, degrees = Counter(), Counter()
bad, actualneg, zero = [], [], []
extremum = (0, None)
for a in dom:
    lam = parts[a]
    terms = [(i, j, int(N[a, i, j])) for i in range(11) for j in range(17)
             if N[a, i, j]]
    if not terms:
        zero.append(lam)
        continue
    I = max(i for i, j, v in terms)
    degrees[I] += 1
    C = {}
    local = Counter()
    failures = []
    def record(group, label, v):
        sig = (v > 0) - (v < 0)
        counts[group, sig] += 1
        local[group, sig] += 1
        if sig < 0 and group != "direct":
            failures.append((group, label, v))

    for k in range(1, I+10):
        D = 16*k+1
        c = [0]*(D+10)
        for i, j, v in terms:
            c[i+k*j] += v
        # Exact convolution with binom(d+8,8), using nine prefix sums.
        for _ in range(9):
            c = list(accumulate(c))
        assert not any(c[D+1:]) and c[:D+1] == c[D::-1]
        C[k] = c[:8*k+1]
        for d, v in enumerate(C[k]):
            if v < 0:
                actualneg.append((lam, k, d, v))
            if k <= I:
                record("direct", (k, d), v)
                if v > extremum[0]:
                    extremum = (v, (lam, k, d))
        if k == 1 and a != target:
            assert not any(c)

    for m in range(8):
        for r in range(I):
            vals = [C[k][m*k+r] for k in range(I+1, I+10)]
            for b, v in enumerate(dif1(vals)):
                record("fixed-r", (m, r, b), v)
        def wedge(x, y):
            k = I+1+x+y
            return C[k][m*k+I+x]
        for ab, v in dif2(wedge):
            record("wedge", (m, *ab), v)
    for b, v in enumerate(dif1([C[k][8*k] for k in range(I+1, I+10)])):
        record("boundary", b, v)
    if failures:
        bad.append((lam, len(failures), failures[:5]))
    print(lam, "I", I, "nonzero N_ij", len(terms),
          "direct (+,0,-)", tuple(local["direct", s] for s in (1, 0, -1)),
          "negative differences", len(failures))

print("Identically zero dominated numerators:", zero)
print("Actual q-degrees:", sorted(degrees.items()))
for group in ("direct", "fixed-r", "wedge", "boundary"):
    print(group, "(positive,zero,negative)", tuple(counts[group, s] for s in (1, 0, -1)))
print("Largest directly tested coefficient (value, (lambda,k,d)):", extremum)
print("Negative sampled totals:", len(actualneg), actualneg[:10])
print("Uncertified targets and first negative differences:", bad)
```
