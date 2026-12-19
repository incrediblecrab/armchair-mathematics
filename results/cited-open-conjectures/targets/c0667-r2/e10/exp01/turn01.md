```python
from bisect import bisect_right
from functools import cache, lru_cache
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

N, D, S, H = 25, 1 << 30, 1 << 20, 1 << 50
den_tau = 8192
size, children, P, Q = [], [], [], []

def forests(m, last):
    if m == 0:
        yield ()
        return
    for j in range(min(last, bisect_right(size, m) - 1) + 1):
        for tail in forests(m - size[j], j):
            yield (j,) + tail

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return c

# Descending coefficients: P=det(zI-A), Q=det(zI-A_root-deleted).
for s in range(1, 13):
    last = len(size) - 1
    for v in forests(s - 1, last):
        p, q = [1, 0], [1]
        for j in v:
            a, b = mul(p, P[j]), mul(q, Q[j])
            for i, x in enumerate(b):
                a[i+2] -= x
            p, q = a, mul(q, P[j])
        size.append(s)
        children.append(v)
        P.append(p)
        Q.append(q)

types = len(size)
print("rooted counts:", [size.count(s) for s in range(1, 13)], flush=True)

@cache
def scaled(d):
    def convert(polys):
        return [tuple(c*d**i for i, c in enumerate(p) if i) for p in polys]
    return convert(P), convert(Q)

def ev(coeff, u):
    a = 1
    for c in coeff:
        a = a*u + c
    return a

PD, QD = scaled(D)
upper = []
for j, v in enumerate(children):
    lo = max((upper[k] for k in v), default=0)
    hi = 4*D  # rho^2 <= 11
    # Above all child radii, P/Q is strictly increasing with its zero at rho.
    while hi - lo > 1:
        m = (hi + lo)//2
        if ev(PD[j], m) > 0:
            hi = m
        else:
            lo = m
    assert ev(PD[j], hi) > 0 and ev(PD[j], lo) <= 0
    upper.append(hi)

order = sorted(range(types), key=lambda j: (upper[j], j))
rank = [0]*types
for r, j in enumerate(order):
    rank[j] = r

@cache
def remainder_forests(m):
    return [(v, max((rank[j] for j in v), default=-1))
            for v in forests(m, types-1)]

@lru_cache(maxsize=1)
def green_floors(u):
    w = u + D//den_tau
    return [(D*D*ev(QD[j], w))//ev(PD[j], w) if upper[j] <= u else 0
            for j in range(types)]

dp = [1] + [0]*24
bulk = full = 0
pending = []
for r, j in enumerate(order):
    s = size[j]
    # dp counts multisets from the current prefix, with unrestricted repetition.
    for t in range(s, 25):
        dp[t] += dp[t-s]
    group = dp[24-s]  # remove one copy of the largest-ranked branch
    w = upper[j] + D//den_tau
    p, q = ev(PD[j], w), ev(QD[j], w)
    assert p > 0 and q > 0

    # At least one other branch exists. Its diagonal resolvent is >= 1/z.
    # This tests G_j(z)+1/z > z at z=w/D, exactly.
    if D*D*(w*q + p) > w*w*p:
        bulk += group
        continue

    g = green_floors(upper[j])
    found = 0
    for v, maxrank in remainder_forests(24-s):
        if maxrank > r:
            continue
        found += 1
        if g[j] + sum(g[k] for k in v) > w:
            full += 1
        else:
            pending.append((j,) + v)
    assert found == group

print("centroid classes, bulk Schur, full Schur, pending:",
      dp[24], bulk, full, len(pending), flush=True)
assert dp[24] == bulk + full + len(pending) == 104636890

def edges(v):
    e = []
    def grow(parent, j):
        node = len(e) + 1
        e.append((parent, node))
        for k in children[j]:
            grow(node, k)
    for j in v:
        grow(0, j)
    assert len(e) == 24
    return e

def approx(v):
    a = np.zeros((25, 25))
    for i, j in edges(v):
        a[i,j] = a[j,i] = 1
    return np.linalg.eigvalsh(a)[-2:][::-1]

@cache
def branch_oracle(d):
    pd, qd = scaled(d)
    @lru_cache(maxsize=65536)
    def branch(j, u):
        p, q = ev(pd[j], u), ev(qd[j], u)
        # u/d has odd numerator and is nonintegral, so neither monic
        # integer determinant can vanish.
        assert p and q
        neg = 0
        if u*D < upper[j]*d:
            neg = sum(branch(k, u)[0] for k in children[j])
            neg += (p < 0) != (q < 0)
        return neg, p, d*d*q
    return branch

def isolate(v, estimates, d):
    branch = branch_oracle(d)
    @cache
    def above(u):
        a, b, neg = u, 1, 0
        for j in v:
            n, p, dq = branch(j, u)
            neg += n
            a, b = a*p - b*dq, b*p
        assert a and b
        return neg + ((a < 0) != (b < 0))

    ends = []
    for k, estimate in enumerate(estimates, 1):
        l = (int(np.floor(estimate*d)) - 1)//2
        h = l+1
        step = 1
        while above(2*l+1) < k:
            l -= step
            step *= 2
        step = 1
        while above(2*h+1) >= k:
            h += step
            step *= 2
        while h-l > 1:
            m = (l+h)//2
            if above(2*m+1) >= k:
                l = m
            else:
                h = m
        ends.extend((2*l+1, 2*h+1))
    a, b, c, e = ends
    return (a-e, b-c), tuple(ends), tuple(above(u) for u in ends)

lookup = {v: j for j, v in enumerate(children)}
comets = {}
comet_bounds = []
for k in range(12):
    j = lookup[(0,)*k]
    for _ in range(11-k):
        j = lookup[(j,)]
    v = (j, j)
    assert size[j] == 12
    comets.setdefault(v, []).append(k)
    bounds, ends, counts = isolate(v, approx(v), H)
    comet_bounds.append(bounds)
    print("comet", k, "H*gap", bounds,
          "H*root endpoints", ends, "counts above", counts)

assert comet_bounds[5][1]*den_tau < H
coarse_out = fine_out = 0
survivors = []
for v in pending:
    est = approx(v)
    bounds, _, _ = isolate(v, est, S)
    if bounds[0]*den_tau >= S:
        coarse_out += 1
        continue
    bounds, ends, counts = isolate(v, est, H)
    if bounds[0]*den_tau >= H:
        fine_out += 1
    else:
        survivors.append((bounds, ends, counts, v))

print("pending excluded at coarse/fine precision:", coarse_out, fine_out)
print("remaining:", len(survivors), "H =", H)
for bounds, ends, counts, v in sorted(survivors):
    print("H*gap", bounds, "H*root endpoints", ends, "counts above", counts,
          "comet k", comets.get(v), "edges", edges(v) if v not in comets else "-")
    if bounds[1] < min(lo for lo, hi in comet_bounds):
        print("CERTIFIED COUNTEREXAMPLE:", edges(v))
assert bulk + full + coarse_out + fine_out + len(survivors) == dp[24]
winner = [z for z in survivors if 5 in comets.get(z[3], [])]
print("C(5,15) certified unique at order 25:",
      len(winner) == 1 and all(z == winner[0] or z[0][0] > winner[0][0][1]
                               for z in survivors))
```
