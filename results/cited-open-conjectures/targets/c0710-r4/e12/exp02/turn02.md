```python
from collections import Counter, defaultdict
from math import gcd, isqrt
import numpy as np

# First handle separated pairs, k>d; the shared-root case k=d is separate.
Ns = (70, 77)
def hits(N, a, q):
    out = []
    for i in range(N):
        x = a+i*q
        if x >= 0:
            r = isqrt(x)
            if r*r == x:
                out.append((i, r))
    return out

bench = {N: len(hits(N, 1, 24)) for N in Ns}
assert bench == {70: 13, 77: 14}
hist = {N: Counter() for N in Ns}
ties = {N: set() for N in Ns}
best = {N: (-1, None) for N in Ns}
configs = Counter()

def score(u, v, d, k, t, s):
    # z=t/s. Clear 2s from all four roots, then remove their common gcd.
    roots = (t*v-s*u, t*v+s*u, t*u-s*v, t*u+s*v)
    g = gcd(*roots)
    x, y, X, Y = (r//g for r in roots)
    D = y*y-x*x
    h = d//gcd(d, D)
    m = next(j for j in range(1, h+1) if j*j % h == 0)
    a, q = (m*x)**2, m*m*D//d
    assert q > 0 and all(a+i*q == (m*r)**2
                          for i, r in ((0,x), (d,y), (k,X), (k+d,Y)))
    for N in Ns:
        slack = N-1-k-d
        if slack < 0:
            continue
        configs[N] += 1
        a0 = a-slack*q
        bits = [n >= 0 and isqrt(n)**2 == n
                for n in range(a0, a0+(N+slack)*q, q)]
        count = sum(bits[:N])
        for off in range(slack+1):
            if off:
                count += bits[off+N-1]-bits[off-1]
            hist[N][count] += 1
            if count == bench[N]:
                ties[N].add((a0+off*q, q))
            if count > best[N][0]:
                start = a0+off*q
                cert = hits(N, start, q)
                assert len(cert) == count
                best[N] = (count, (N, start, q, cert, (u,v,d,k,t,s)))
                if count > bench[N]:
                    print("COUNTEREXAMPLE", best[N], flush=True)

# Multiples of (d,k) give the same z, but each gets its own step and windows.
groups = defaultdict(list)
for d in range(1, 7):
    for k in range(d+1, 77-d):
        g = gcd(d,k)
        groups[d//g, k//g].append((d,k))

U, V = np.tril_indices(1000, -1)
U, V = U.astype(np.int64)+1, V.astype(np.int64)+1
keep = np.gcd(U,V) == 1
U, V = U[keep], V[keep]
uv, delta = U*V, U*U-V*V
assert (2*75*1000**2)**2 + (6*1000**2)**2 < 2**63
mod = 64*63*65
qr = np.zeros(mod, dtype=bool)
qr[np.arange(mod, dtype=np.int64)**2 % mod] = True
solutions = 0

for (d0,k0), placements in groups.items():
    rad = (2*k0*uv)**2 + (d0*delta)**2
    # z*v >= u iff d0*delta^2 <= 4*k0*(uv)^2.
    possible = qr[rad % mod] & (d0*delta**2 <= 4*k0*uv**2)
    for i in np.flatnonzero(possible):
        n = int(rad[i])
        w = isqrt(n)
        if w*w != n:
            continue
        u, v = int(U[i]), int(V[i])
        t, s = 2*k0*u*v+w, d0*(u*u-v*v)
        g = gcd(t,s)
        t, s = t//g, s//g
        assert t*v >= s*u
        solutions += 1
        for d,k in placements:
            score(u,v,d,k,t,s)

print("coprime increment pairs", len(U), "reduced k/d ratios", len(groups),
      "admissible (u,v,ratio) solutions", solutions)
for N in Ns:
    print("N", N, "separated configurations", configs[N],
          "window incidences by hits", sorted(hist[N].items()),
          "distinct normalized (a,q) ties", len(ties[N]),
          "tie steps", sorted({q for a,q in ties[N]}), "best", best[N])
```
