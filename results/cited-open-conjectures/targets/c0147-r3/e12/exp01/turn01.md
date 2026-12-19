```python
import math
import time
from functools import cache
from collections import Counter
import numpy as np
from sympy import nextprime, primitive_root

start = time.monotonic()
n = 11
order = n - 1
bound = 2**n * math.factorial(n)**2

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s-a, a):
            yield (a,) + tail

shapes = sorted(partitions(n, n))
N = len(shapes)
prefix = np.cumsum([s + (0,)*(n-len(s)) for s in shapes], axis=1)
allowed = [np.flatnonzero(np.all(prefix <= row, axis=1)) for row in prefix]
cells = [[(length-j-1, 1+sum(v > j for v in s[i+1:]))
          for i, length in enumerate(s) for j in range(length)] for s in shapes]
B = [sum(a for a, b in c) for c in cells]
T = [sum(b for a, b in c) for c in cells]

@cache
def character(beta, rho):
    if not rho:
        return int(beta == tuple(range(n-1, -1, -1)))
    r = rho[0]
    ans = 0
    for i, b in enumerate(beta):
        c = b-r
        if c < 0 or c in beta:
            continue
        height = sum(c < v < b for v in beta)
        new = tuple(sorted(beta[:i]+(c,)+beta[i+1:], reverse=True))
        ans += (-1)**height * character(new, rho[1:])
    return ans

betas = [tuple(n-1-i+v for i, v in enumerate(s+(0,)*(n-len(s)))) for s in shapes]
X = np.array([[character(beta, rho) for rho in shapes] for beta in betas], dtype=np.int64)
z = [math.prod(r**v * math.factorial(v) for r, v in Counter(rho).items()) for rho in shapes]
assert np.array_equal((X * np.array([math.factorial(n)//v for v in z])) @ X.T,
                      math.factorial(n)*np.eye(N, dtype=np.int64))
print("shapes, dominated pairs, distinct grid points:",
      N, sum(map(len, allowed)),
      sum(1+max(t for b, t in zip(B, T) if b >= i) for i in range(max(B)+1)), flush=True)

def interpolate(p):
    g = int(primitive_root(p))
    m = 1+max(max(B), max(T))
    nodes = [pow(g, i+1, p) for i in range(m)]
    powers = np.array([[pow(v, r, p) for r in range(n+1)] for v in nodes], dtype=np.int64)
    wq = np.ones((m, N), dtype=np.int64)
    for h, rho in enumerate(shapes):
        for r in rho:
            wq[:, h] = wq[:, h]*((1-powers[:, r]) % p) % p
    wt = np.array([[pow(int(v)*zr % p, -1, p) for v, zr in zip(row, z)]
                   for row in wq], dtype=np.int64)
    E = [np.empty((b+1, t+1, len(I)), dtype=np.int64) for b, t, I in zip(B, T, allowed)]
    ident = np.eye(N, dtype=np.int64)
    for qi in range(max(B)+1):
        need = [h for h in range(N) if qi <= B[h]]
        nt = 1+max(T[h] for h in need)
        w = wt[:nt]*wq[qi] % p
        G = ((w[:, None, :]*X[None, :, :]) @ X.T) % p
        P = np.broadcast_to(ident, G.shape).copy()
        for h in range(N-1):
            inv = np.array([pow(int(v), -1, p) for v in G[:, h, h]], dtype=np.int64)
            L = (G[:, h+1:, h]*inv[:, None] % p)[:, :, None]
            G[:, h+1:, h+1:] = (G[:, h+1:, h+1:] - L*G[:, h:h+1, h+1:]) % p
            P[:, h+1:, :h+1] = (P[:, h+1:, :h+1] - L*P[:, h:h+1, :h+1]) % p
        for h in need:
            t = T[h]+1
            row = P[:t, h, :]
            assert not np.any(row[:, ~np.all(prefix <= prefix[h], axis=1)])
            c = np.ones(t, dtype=np.int64)
            for a, b in cells[h]:
                c = c*((1-powers[qi, a]*powers[:t, b]) % p) % p
            E[h][qi] = c[:, None]*row[:, allowed[h]] % p

    @cache
    def inv_vand(s):
        V = np.array([[pow(v, j, p) for j in range(s)] for v in nodes[:s]], dtype=np.int64)
        I = np.eye(s, dtype=np.int64)
        A = np.concatenate((V, I), axis=1)
        for j in range(s):
            A[j] = A[j]*pow(int(A[j, j]), -1, p) % p
            col = A[:, j].copy()
            col[j] = 0
            A = (A-col[:, None]*A[j]) % p
        assert np.array_equal(A[:, :s], I)
        return A[:, s:]

    result = []
    for e in E:
        b, t, l = e.shape
        u = (inv_vand(b) @ e.reshape(b, -1) % p).reshape(b, t, l)
        f = (inv_vand(t) @ u.transpose(1, 0, 2).reshape(t, -1) % p).reshape(t, b, l)
        result.append(f)
    return result

M = 1
F = None
for ix in range(3):
    p = int(nextprime(3_000_000+1000*ix))
    R = interpolate(p)
    if F is None:
        F = R
    else:
        inv = pow(M, -1, p)
        for h, r in enumerate(R):
            delta = (r-F[h] % p)*inv % p
            if M*p > np.iinfo(np.int64).max:
                delta = delta.astype(object)
            F[h] = F[h]+M*delta
    M *= p
    print("finished interpolation prime", p, "elapsed", round(time.monotonic()-start, 1), flush=True)
assert M > 2*bound
max_abs = nz = 0
for h, f in enumerate(F):
    f = np.where(f > M//2, f-M, f)
    mag = int(np.max(np.abs(f)))
    assert mag <= bound and np.array_equal(f, (-1)**n*f[::-1, ::-1])
    max_abs = max(max_abs, mag)
    nz += np.count_nonzero(f)
    F[h] = f.astype(np.int64) if mag <= np.iinfo(np.int64).max else f
    diag = np.zeros((T[h]+1, B[h]+1), dtype=object)
    diag[0, 0] = 1
    for a, b in cells[h]:
        diag[b:, a:] -= diag[:-b, :B[h]+1-a].copy()
    assert np.array_equal(diag, F[h][:, :, -1])
print("CRT modulus, signed bound, max |b_ai|, nonzero b_ai:", M, bound, max_abs, nz, flush=True)

direct = Counter()
newton = Counter()
unresolved = set()
examples = []
seed = None

def assess(v, h, kind, u, w):
    newton["entries"] += v.size
    newton["positive"] += np.count_nonzero(v > 0)
    neg = v < 0
    count = np.count_nonzero(neg)
    if count:
        newton["negative"] += count
        bad_l = np.flatnonzero(neg.reshape(-1, v.shape[-1]).any(axis=0))
        unresolved.update((h, int(allowed[h][l])) for l in bad_l)
        if len(examples) < 6:
            pos = tuple(map(int, np.argwhere(neg)[0]))
            examples.append((shapes[h], shapes[allowed[h][pos[-1]]], kind, u, w,
                             pos[:-1], int(v[pos])))

for h, f in enumerate(F):
    b, t, I = B[h], T[h], allowed[h]
    l = len(I)
    small = []
    high = {}
    for k in range(1, b+order+3):
        top = b+k*t
        D = top-n
        C = np.zeros((max(top+1, (t+1)*k), l), dtype=object)
        for i in range(t+1):
            C[k*i:k*i+b+1] += f[i]
        for _ in range(n):
            np.cumsum(C, axis=0, out=C)
        assert not np.any(C[D+1:]) and np.array_equal(C[:D+1], C[D::-1])
        if k == 1:
            assert not np.any(C[:, :-1])
        if np.any(C < 0):
            d, col = map(int, np.argwhere(C < 0)[0])
            print("ACTUAL NEGATIVE: mu, lambda, k, d, coefficient:",
                  shapes[h], shapes[I[col]], k, d, int(C[d, col]), flush=True)
            raise SystemExit
        if shapes[h] == (5, 4, 2) and k == 3:
            col = list(I).index(shapes.index((3, 2, 2, 2, 1, 1)))
            support = np.flatnonzero(C[:, col])
            lo, hi = int(support[0]), int(support[-1])
            seed = (lo, hi, C[lo:lo+4, col].tolist())
        if k <= b:
            direct["shape_k"] += 1
            direct["polynomials"] += l
            direct["identically_zero"] += l-np.count_nonzero(np.any(C[:D+1] != 0, axis=0))
            direct["entries"] += (D+1)*l
            direct["positive"] += np.count_nonzero(C[:D+1])
        else:
            bands = C[:(t+1)*k].reshape(t+1, k, l)
            if k <= b+1+order:
                small.append(bands[:, :b+1, :].copy())
            s = k-b-2
            for y in range(s+1):
                high[s-y, y] = bands[:, b+1+y, :].copy()

    # Fixed r<=b: x=k-b-1. Differences at x=0 suffice.
    V = np.stack(small)
    for u in range(order+1):
        assess(V[0], h, "fixed r", u, 0)
        if u < order:
            V = np.diff(V, axis=0)

    # r>b: x=k-r-1, y=r-b-1. Test all mixed orders u+w<=10 at (0,0).
    layers = [[high[x, y] for y in range(order+1-x)] for x in range(order+1)]
    for u in range(order+1):
        V = np.stack(layers[0])
        for w in range(order+1-u):
            assess(V[0], h, "moving r", u, w)
            if w < order-u:
                V = np.diff(V, axis=0)
        layers = [[layers[x+1][y]-layers[x][y] for y in range(order-u-x)]
                  for x in range(order-u)]
    if (h+1) % 14 == 0:
        print("finished all-k tests for", h+1, "shapes; elapsed",
              round(time.monotonic()-start, 1), flush=True)

print("direct checks, 1<=k<=B:", dict(direct))
print("Newton differences, k>B:", dict(newton))
print("unresolved dominated pairs:", len(unresolved), "negative difference examples:", examples)
print("certified dominated pairs:", sum(map(len, allowed))-len(unresolved),
      "outside dominance:", N*N-sum(map(len, allowed)))
print("seed (5,4,2);(3,2,2,2,1,1);k=3: support endpoints and first four coefficients:", seed)
```
