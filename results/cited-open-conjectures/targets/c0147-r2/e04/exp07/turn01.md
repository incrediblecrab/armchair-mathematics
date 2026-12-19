```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
from operator import sub

beta = (5, 3, 2, 1)
n = sum(beta)
fac = factorial(n)

def cells(shape):
    for i, row in enumerate(shape, 1):
        for j in range(1, row + 1):
            yield i, j, row - j, sum(r >= j for r in shape[i:])

def parts(m, cap):
    if not m:
        yield ()
    for r in range(min(m, cap), 0, -1):
        for tail in parts(m-r, r):
            yield (r,) + tail

def times_binomial(a, h):
    b = a + [0]*h
    for i, x in enumerate(a):
        b[i+h] -= x
    return b

def divide_binomial(a, h):
    b = a.copy()
    for i in range(h, len(b)):
        b[i] += b[i-h]
    assert len(b) > h and not any(b[-h:]), ("inexact division", h)
    return b[:-h]

def brackets(a, lengths):
    for h in sorted(lengths):
        assert h >= 1
        if h > 1:
            s = list(accumulate(a))
            a = list(map(sub, s + [s[-1]]*(h-1), [0]*h + s))
    return a

def E(shape, k):
    return [arm+1+k*leg for _, _, arm, leg in cells(shape)]

A = sum(a for _, _, a, _ in cells(beta))
L = sum(l+1 for _, _, _, l in cells(beta))
k0 = A+1
K = A+k0*L
cycles = list(parts(n, n))
shapes = [p for p in cycles if all(sum(p[:i]) <= sum(beta[:i]) for i in range(1, n+1))]
ib = shapes.index(beta)

# Symmetric-group characters by bead moves (Murnaghan--Nakayama).
@cache
def chi(beads, cyc):
    if not cyc:
        return 1
    r = cyc[0]
    ans = 0
    for b in beads:
        u = b-r
        if u < 0 or u in beads:
            continue
        moved = tuple(sorted((set(beads)-{b}) | {u}, reverse=True))
        ans += (-1)**sum(u < v < b for v in beads) * chi(moved, cyc[1:])
    return ans

def beads(p):
    return tuple(n-1-i+x for i, x in enumerate(p+(0,)*(n-len(p))))

X = [[chi(beads(p), rho) for rho in cycles] for p in shapes]
z = [prod(r**m * factorial(m) for r, m in Counter(rho).items()) for rho in cycles]
rows = [[(r, v*(fac//z[r])) for r, v in enumerate(row) if v] for row in X]
cols = [[(i, X[i][r]) for i in range(len(X)) if X[i][r]] for r in range(len(cycles))]
assert all(sum(v*X[j][r] for r, v in row) == fac*(i == j)
           for i, row in enumerate(rows) for j in range(len(X)))

# Compute the Schur coefficients of unnormalized J_beta(q,q^k0) from (2.1).
# The Gram matrix has identity constant term, so degrees can be solved in order.
diag = [1]
for _, _, a, l in cells(beta):
    diag = times_binomial(diag, a+k0*(l+1))
assert len(diag) == K+1
weights = []
for rho in cycles:
    w = [1]+[0]*K
    for r in rho:
        for d in range(K, r-1, -1):
            w[d] -= w[d-r]
        for d in range(k0*r, K+1):
            w[d] += w[d-k0*r]
    weights.append([(h, v) for h, v in enumerate(w) if h and v])

J = [[0]*(K+1) for _ in shapes]
U = [[0]*(K+1) for _ in cycles]
for d in range(K+1):
    old = [sum(v*u[d-h] for h, v in w if h <= d) for u, w in zip(U, weights)]
    for i, row in enumerate(rows):
        if i == ib:
            J[i][d] = diag[d]
        else:
            J[i][d], rem = divmod(-sum(v*old[r] for r, v in row), fac)
            assert rem == 0
    for r, col in enumerate(cols):
        U[r][d] = sum(v*J[i][d] for i, v in col)

# Full polynomial residual, not a check through the truncation degree.
cleared = []
for u, rho in zip(U, cycles):
    for i in range(1, n+1):
        u = times_binomial(u, k0*i)
    for r in rho:
        u = times_binomial(u, r)
    for r in rho:
        u = divide_binomial(u, k0*r)
    cleared.append(u)
for i, row in enumerate(rows):
    if i != ib:
        residual = [0]*len(cleared[0])
        for r, v in row:
            for d, c in enumerate(cleared[r]):
                residual[d] += v*c
        assert not any(residual), shapes[i]
print("Gram certificate: A,L,k0,K,lower residuals =", A, L, k0, K, len(shapes)-1, flush=True)

# Polynomiality and simultaneous inversion bound the bidegrees of J by (A,L).
# Since k0>A, the certified specialization encodes every signed coefficient.
etas = [(2,)*j+(1,)*(n-2*j) for j in range(6)]
layers = [[(d % k0, d // k0, x) for d, x in enumerate(J[shapes.index(eta)]) if x]
          for eta in etas]
totals = {name: Counter() for name in ("seed", "lift")}
cancelled = 0
examples = []

def record(name, a, shift, shape, target, k, j):
    t = totals[name]
    t["tested"] += 1
    nz = [i for i, v in enumerate(a) if v]
    if not nz:
        return None
    lo, hi = nz[0], nz[-1]
    t["nonzero"] += 1
    t["positive coefficients"] += sum(v > 0 for v in a)
    t["negative coefficients"] += sum(v < 0 for v in a)
    t["interior zeros"] += hi-lo+1-len(nz)
    if min(a) < 0:
        d = next(i for i, v in enumerate(a) if v < 0)
        examples.append((name, shape, target, k, j, d+shift, a[d]))
    return (lo+shift, hi+shift, a[lo], a[hi])

for k in range(5, 31):
    mu = tuple(2*k-x for x in (1, 2, 3, 5))
    eb, em = E(beta, k), E(mu, k)
    cancelled += int(not (Counter(eb)-Counter(em)))
    shift = (k-1)*(4*k-11)
    S, T = [], []
    for j, layer in enumerate(layers):
        a = [0]*(A+k*L+1)
        for i, h, v in layer:
            a[i+k*h] += v
        for _ in range(n):
            a = divide_binomial(a, 1)
        if j == 0:
            column = [0]*A + brackets([1], [k*i-jj+1 for i, jj, _, _ in cells(beta)])
            assert column == a[:len(column)] and not any(a[len(column):])
            a = column
        S.append(record("seed", a, 0, beta, etas[j], k, j))
        lam = (2,)*(4*k-11+j)+(1,)*(11-2*j)
        numerator = brackets(a, em)
        lifted = numerator
        for h in eb:
            if h > 1:
                lifted = divide_binomial(times_binomial(lifted, 1), h)
        assert brackets(lifted, eb) == numerator, (k, j)
        T.append(record("lift", lifted, shift, mu, lam, k, j))
    if k in (5, 10, 20, 30):
        print("k", k, "(first degree,last degree,first coeff,last coeff):",
              "seeds", S, "lifts", T, flush=True)

print("Exact factor-multiset containment E_beta in E_mu:", cancelled, "of 26")
print("Totals:", {s: dict(t) for s, t in totals.items()})
print("Negative witnesses (shape,target,k,j,degree,coefficient):", examples)
```
