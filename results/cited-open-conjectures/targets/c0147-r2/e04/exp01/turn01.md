```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
import numpy as np

def zeros(*shape):
    return np.zeros(shape, dtype=object)

def times1(f, s):
    g = zeros(len(f) + s, *f.shape[1:])
    g[:len(f)] += f
    g[s:] -= f
    return g

def over1(f, s):
    g = f.copy()
    for r in range(s):
        g[r::s] = np.cumsum(f[r::s], axis=0)
    assert not g[-s:].any(), ("inexact division", s)
    return g[:-s]

def minus(f, g):
    a = zeros(max(len(f), len(g)), *f.shape[1:])
    a[:len(f)] += f
    a[:len(g)] -= g
    return a

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((r,) + x for r in range(min(n, bound), 0, -1)
                 for x in parts(n-r, r))

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    m = len(lam)
    beads = tuple(x + m-1-i for i, x in enumerate(lam))
    ans = 0
    for b in beads:
        c = b-rho[0]
        if c < 0 or c in beads:
            continue
        moved = sorted((set(beads)-{b}) | {c}, reverse=True)
        nu = tuple(v for i, x in enumerate(moved) if (v := x-m+1+i))
        ans += (-1)**sum(c < y < b for y in beads) * chi(nu, rho[1:])
    return ans

def gram(mu, shapes, cycles, cells, slopes):
    n = sum(mu)
    fact = factorial(n)
    X = np.array([[chi(lam, rho) for rho in cycles] for lam in shapes], dtype=object)
    z = [prod(r**m * factorial(m) for r, m in Counter(rho).items()) for rho in cycles]
    scale = np.array([fact//v for v in z], dtype=object)
    assert np.array_equal((X*scale) @ X.T, fact*np.eye(len(shapes), dtype=object))
    numerators = {}
    for k in slopes:
        G = np.array([1], dtype=object)
        for a, l in cells:
            G = np.convolve(G, np.ones(a+k*l, dtype=object))
        D = len(G)-1
        F = zeros(len(shapes), D+1)
        F[0] = G
        if k != 1:
            H = np.array([1], dtype=object)
            for j in range(1, n+1):
                H = times1(H, k*j)
            weights = []
            for rho, mult in zip(cycles, scale):
                w = H
                for r in rho:
                    w = times1(w, r)
                for r in rho:
                    w = over1(w, k*r)
                weights.append(mult*w)
            W = np.array(weights, dtype=object)
            Y = zeros(len(cycles), D+1)
            for d in range(D+1):
                if d:
                    u = min(d, W.shape[1]-1)
                    tail = (W[:, 1:u+1] * Y[:, d-u:d][:, ::-1]).sum(axis=1)
                    rhs = -(X[1:] @ tail)
                    assert not (rhs % fact).any()
                    F[1:, d] = rhs // fact
                Y[:, d] = X.T @ F[:, d]
            # Full cleared Gram identity, including every coefficient beyond D.
            WY = np.stack([np.convolve(w, y) for w, y in zip(W, Y)])
            assert not (X[1:] @ WY).any()
        assert np.array_equal(F[0], G) and np.array_equal(F, F[:, ::-1])
        N = F.T.copy()
        for _ in range(n):
            N = times1(N, 1)
        numerators[k] = N
        print("Gram", mu, k, "D/nonzero/positive",
              D, sum(row.any() != 0 for row in F), int((F > 0).sum()), flush=True)
    return numerators

def elementary(mu, shapes, cells):
    state = {(): 1}
    n = 0
    for j in range(mu[0]):
        n += sum(x > j for x in mu)
        new = {}
        for nu in parts(n, n):
            v = sum(w for old, w in state.items() if len(old) <= len(nu)
                    and all(0 <= y-(old[i] if i < len(old) else 0) <= 1
                            for i, y in enumerate(nu)))
            if v:
                new[nu] = v
        state = new
    assert set(state) == set(shapes)
    E = np.array([[state[x] for x in shapes]], dtype=object)
    for _, l in cells:
        E = times1(E, l)
    return E

def evaluate(P, m, exponent):
    f = zeros(1 + max((exponent(i, h) for i, h in P), default=0), m)
    for (i, h), v in P.items():
        f[exponent(i, h)] += v
    return f

def addmultiple(P, M, i, h, v):
    for (u, w), c in M.items():
        key = (i+u, h+w)
        P[key] = P.get(key, 0) + c*v

def reconstruct(N, E, slopes, A, L):
    m = E.shape[1]
    P, M, used = {}, {(0, 0): 1}, []
    for s in slopes:
        R = minus(N[s], evaluate(P, m, lambda i,h: i+s*h))
        assert not R[:sum(used)].any()
        R = R[sum(used):]
        for p in used:
            R = over1(R, s-p)
        for d, v in enumerate(R):
            if v.any():
                addmultiple(P, M, d % s, d//s, v)
        new = defaultdict(int)
        for (i, h), c in M.items():
            new[i+s, h] += c
            new[i, h+1] -= c
        M = {key: c for key, c in new.items() if c}
        used.append(s)
    if sum(used) == A:
        T = minus(E, evaluate(P, m, lambda i,h: h))
        for _ in used:
            T = over1(T, 1)
        for h, v in enumerate(T):
            if v.any():
                addmultiple(P, M, 0, h, v)
    else:
        assert sum(used) > A
    P = {key: v for key, v in P.items() if v.any()}
    assert all(0 <= i <= A and 0 <= h <= L for i,h in P)
    assert not minus(E, evaluate(P, m, lambda i,h: h)).any()
    for s, f in N.items():
        assert not minus(f, evaluate(P, m, lambda i,h: i+s*h)).any()
    B = zeros(A+1, L+1, m)
    for (i,h), v in P.items():
        B[i,h] = v
    return B

def experiment(mu, slopes):
    n = sum(mu)
    cells = [(x-1-j, 1+sum(y > j for y in mu[i+1:]))
             for i,x in enumerate(mu) for j in range(x)]
    A, L = map(sum, zip(*cells))
    cycles = parts(n, n)
    shapes = [lam for lam in cycles
              if all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1, n+1))]
    m = len(shapes)
    assert shapes[0] == mu and shapes[-1] == (1,)*n
    N = gram(mu, shapes, cycles, cells, (1, 3, 4, 5))
    E = elementary(mu, shapes, cells)
    B = reconstruct(N, E, slopes, A, L)
    assert np.array_equal(B, (-1)**n * B[::-1, ::-1])
    for u in range(n):
        U = sum(comb(i,u)*B[i] for i in range(A+1))
        for v in range(n-u):
            assert not sum(comb(h,v)*U[h] for h in range(L+1)).any()
    digest = sha256(",".join(map(str, B.flat)).encode()).hexdigest()
    print("layers", mu, (A,L), "nonzero entries", np.count_nonzero(B),
          "Taylor zero tests", m*n*(n+1)//2, "sha256", digest, flush=True)

    # All coefficient arrays are integers. The last Schur target is the settled column.
    Q = {}
    direct = []
    actual = []
    for k in range(1, A+n+2):
        f = zeros(A+k*L+1, m)
        for h in range(L+1):
            f[k*h:k*h+A+1] += B[:,h]
        for _ in range(n):
            f = over1(f, 1)
        if k in N:
            g = f
            for _ in range(n):
                g = times1(g, 1)
            assert not minus(g, N[k]).any()
        f = f[:, :-1]
        bad = np.argwhere(f < 0)
        if len(bad):
            d, z = map(int, bad[0])
            actual.append((shapes[z], k, d, int(f[d,z])))
        if k <= A:
            direct.append((k, sum(bool(row.any()) for row in f.T),
                           int((f > 0).sum()), len(bad)))
        g = zeros(max(len(f), (L+1)*k), m-1)
        g[:len(f)] = f
        Q[k] = g
    print("direct (k,nonzero targets,positive coefficients,negative coefficients)",
          direct, flush=True)

    J = L if A >= n else L-1
    assert A <= n
    js = np.arange(J+1)
    stats = {"band": [0,0,0], "gap": [0,0,0]}
    failures = []
    def inspect(name, orders, X):
        st = stats[name]
        st[0] += X.size
        st[1] += int((X == 0).sum())
        bad = np.argwhere(X < 0)
        st[2] += len(bad)
        for index in bad[:max(0, 8-len(failures))]:
            idx = tuple(map(int, index))
            failures.append((name, orders, idx[:-1], shapes[idx[-1]], int(X[idx])))

    bands = np.stack([Q[k][k*js[:,None]+np.arange(A+1)[None,:]]
                      for k in range(A+1, A+n+1)])
    for u in range(n):
        inspect("band", (u,), bands[0])
        bands = np.diff(bands, axis=0)
    grid = {}
    for a in range(n):
        for b in range(n-a):
            k, r = A+2+a+b, A+1+a
            grid[a,b] = Q[k][k*js+r]
    for u in range(n):
        line = np.stack([grid[0,b] for b in range(n-u)])
        for v in range(n-u):
            inspect("gap", (u,v), line[0])
            line = np.diff(line, axis=0)
        grid = {(a,b): grid[a+1,b]-grid[a,b]
                for a in range(n-u-1) for b in range(n-u-1-a)}

    def certificate(lam, k, d):
        z = shapes.index(lam)
        return sum(int(B[i,h,z])*comb(d-i-k*h+n-1,n-1)
                   for h in range(L+1) for i in range(A+1) if i+k*h <= d)
    for lam, k, d, value in actual:
        assert certificate(lam,k,d) == value < 0
    k = 2
    d = (A+k*L-n)//2
    val = certificate(shapes[1], k, d)
    assert val == Q[k][d,1]
    print("example (mu,lambda,k,d,C)", (mu,shapes[1],k,d,val))
    print("Newton differences (tested,zero,negative)", stats)
    print("failed chamber examples", failures, "actual negatives", actual, flush=True)

experiment((3,3,2,2,1,1), (4,5))
experiment((4,3,3,2,1), (1,3,4,5))
```
