```python
from functools import cache
from math import factorial, prod
from collections import Counter
import hashlib
import numpy as np

mu = (5, 4, 3, 2, 1)
n = sum(mu)
cells = [(w-1-c, 1+sum(v > c for v in mu[i+1:]))
         for i, w in enumerate(mu) for c in range(w)]
A, B = map(sum, zip(*cells))
assert (n, A, B) == (15, 20, 35)

def partitions(m, cap):
    if not m:
        yield ()
    for v in range(min(m, cap), 0, -1):
        for rest in partitions(m-v, v):
            yield (v,) + rest

rho = list(partitions(n, n))
lam = [p for p in rho if all(sum(p[:i]) <= sum(mu[:i])
                             for i in range(1, n+1))]
L, R = len(lam), len(rho)
assert lam[0] == mu and L == 73

@cache
def hooks(p, r):
    l = len(p)
    beta = tuple(v+l-1-i for i, v in enumerate(p))
    ans = []
    for i, x in enumerate(beta):
        y = x-r
        if y < 0 or y in beta:
            continue
        new = sorted(beta[:i]+(y,)+beta[i+1:], reverse=True)
        shape = tuple(v-l+1+j for j, v in enumerate(new) if v-l+1+j)
        ans.append(((-1)**sum(y < v < x for v in beta), shape))
    return ans

@cache
def character(p, cycle):
    if not cycle:
        return int(not p)
    return sum(s * character(v, cycle[1:]) for s, v in hooks(p, cycle[0]))

C = np.array([[character(p, u) for u in rho] for p in lam], dtype=object)
fac = factorial(n)
z = [prod(i**m * factorial(m) for i, m in Counter(u).items()) for u in rho]
CW = C * np.array([fac//v for v in z], dtype=object)
assert np.array_equal(CW @ C.T, fac*np.eye(L, dtype=object))

# U[a,rho] = [v^a] prod_{r in rho}(1-v^r).
U = np.zeros((n+1, R), dtype=object)
U[0] = 1
for col, u in enumerate(rho):
    for v in u:
        U[v:, col] -= U[:-v, col].copy()

norm = np.zeros((B+1, A+1), dtype=object)
norm[0, 0] = 1
for a, b in cells:
    norm[b:, a:] -= norm[:B+1-b, :A+1-a].copy()

T = 18
N = np.zeros((B+1, A+1, L), dtype=object)
Y = np.zeros((T, A+1, R), dtype=object)
W = np.zeros_like(Y)
for j in range(T):
    for a in range(A+1):
        # Y=C^T N, W_rho=U_rho(q)Y_rho/U_rho(t).
        # At this bidegree W=C^T N+rem; its lower Gram rows vanish.
        rem = np.zeros(R, dtype=object)
        for v in range(1, min(n, a)+1):
            rem += U[v]*Y[j, a-v]
        for v in range(1, min(n, j)+1):
            rem -= U[v]*W[j-v, a]
        rhs = -(CW[1:] @ rem)
        assert not np.any(rhs % fac)
        x = N[j, a]
        x[0] = norm[j, a]
        x[1:] = rhs // fac
        Y[j, a] = C.T @ x
        W[j, a] = Y[j, a] + rem
        assert not np.any(CW[1:] @ W[j, a])

N[T:] = -N[:T][::-1, ::-1, :]
assert np.array_equal(N[:, :, 0], norm)
digest = hashlib.sha256(",".join(map(str, N.flat)).encode()).hexdigest()
print("Gram half: targets, nonzero entries, max abs; full SHA256:",
      L, np.count_nonzero(N[:T]), np.max(abs(N[:T])), digest, flush=True)

def stats(x):
    pos = x[x > 0]
    return (int(np.count_nonzero(x < 0)), int(np.count_nonzero(x == 0)),
            int(pos.size), int(x.min()), int(pos.min()) if pos.size else None)

print("Stats format: (negative, zero, positive, minimum, minimum positive)")
# Largest argument on either Newton sampling grid is 19+17*(19+1+34).
umax = max(19+17*54, 34+17*49)
G = np.zeros((T, umax+1, L), dtype=object)
G[:, :A+1] = N[:T]
for _ in range(n):
    np.cumsum(G, axis=1, out=G)

def grid(h, rr, ss):
    r = np.array(rr)[:, None]
    k = r+1+np.array(ss)[None, :]
    out = np.zeros(k.shape+(L,), dtype=object)
    for i in range(h+1):
        out += G[h-i, r+i*k, :]
    return out

bad = []
for h in [2, *range(3, 18), 0, 1]:
    edges = grid(h, range(20), range(35))
    square = edges[:, :20]
    for r, s, l in np.argwhere(square < 0)[:1]:
        k = int(r+1+s)
        bad.append((lam[l], k, int(h*k+r), int(square[r, s, l])))
    strip = edges[:, 20:]
    sd = []
    for b in range(15):
        sd.append(strip[:, 0, :])
        strip = np.diff(strip, axis=1)
    sd = np.stack(sd)
    mixed = grid(h, range(20, 35), range(15))
    md, orders = [], []
    for a in range(15):
        row = mixed[0]
        for b in range(15-a):
            orders.append((a, b))
            md.append(row[0])
            row = np.diff(row, axis=0)
        mixed = np.diff(mixed, axis=0)
    md = np.stack(md)
    print("band", h, "square", stats(square), "strip", stats(sd),
          "mixed", stats(md), flush=True)
    for b, r, l in np.argwhere(sd < 0)[:1]:
        print("negative strip difference", h, int(r), int(b), lam[l], sd[b,r,l])
    for ab, l in np.argwhere(md < 0)[:1]:
        print("negative mixed difference", h, orders[ab], lam[l], md[ab,l])
    if h == 2:
        best = None
        for r in range(20):
            for s in range(20):
                k = r+1+s
                if k < 6:
                    continue
                for l in range(1, L):
                    terms = tuple(G[2-i, r+i*k, l] for i in range(3))
                    if min(terms) < 0 < max(terms) and all(terms):
                        case = (sum(terms), k, 2*k+r, lam[l], terms)
                        if best is None or case < best:
                            best = case
        print("band 2 cancellation (coefficient,k,d,lambda,terms):", best)

for k in range(1, 6):
    D = A+k*B-n
    v = np.zeros((D+n+1, L), dtype=object)
    for j in range(B+1):
        v[k*j:k*j+A+1] += N[j]
    for _ in range(n):
        v = np.cumsum(v, axis=0)
        assert not np.any(v[-1]), ("nonzero division remainder", k)
        v = v[:-1]
    assert np.array_equal(v, v[::-1])
    top = [1]
    for a, b in cells:
        top = np.convolve(np.array(top, dtype=object),
                          np.ones(a+k*b, dtype=object))
    assert np.array_equal(v[:, 0], top)
    if k == 1:
        assert not np.any(v[:, 1:])
    for d, l in np.argwhere(v < 0)[:1]:
        bad.append((lam[l], k, int(d), int(v[d,l])))
    print("direct k", k, "D", D, stats(v), "nonzero Schur polynomials",
          np.count_nonzero(np.any(v != 0, axis=0)), flush=True)
print("Actual negative samples:", bad)
```
