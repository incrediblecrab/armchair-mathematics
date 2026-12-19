```python
from fractions import Fraction
import numpy as np
from sympy import primerange

def gcd_monic(f, g, p):
    a, b = f.copy(), g.copy()  # ascending coefficients
    while len(b) > 1:
        n = len(b)
        inv = pow(int(b[-1]), -1, p)
        for k in range(len(a) - n, -1, -1):
            t = int(a[k+n-1]) * inv % p
            if t:
                a[k:k+n] -= t * b
        # Each entry accumulated at most (len(f)+1)*(p-1)^2 < 2^63.
        rem = a[:n-1] % p
        nz = np.flatnonzero(rem)
        if not len(nz):
            return b * inv % p
        a, b = b, rem[:int(nz[-1])+1]
    return np.array([1], dtype=np.int64)

def monic_Q(r, p, inv):
    # Consecutive coefficients of x^(r-2k) in P_r, starting at its leading term.
    d = r // 2
    q = np.empty(d+1, dtype=np.int64)
    t = 1
    for k in range(d+1):
        q[d-k] = t
        if k < d:
            den = 2*(k+1)*(2*r-2*k-1) % p
            t = -t*(r-2*k)*(r-2*k-1)*inv[den] % p
    return q

def evaluate(poly, c, p):
    v = 0
    for a in reversed(poly):
        v = (v*c + int(a)) % p
    return v

def values(c, p):
    a = b = 1
    yield a
    yield b
    for r in range(2, (p-1)//2+1):
        a, b = b, ((2*r-1)*(c if r%2 == 0 else 1)*b
                   - (r-1)*a)*pow(r, -1, p) % p
        yield b

rows = []
for p in primerange(5, 8193):
    if p % 6 != 5:
        continue
    m = (p-1)//2
    inv = [0, 1]
    for j in range(2, p):
        inv.append(-(p//j)*inv[p%j] % p)
    f = np.zeros(m+1, dtype=np.int64)
    f[0] = f[-1] = 1
    gs = [gcd_monic(f, monic_Q(r, p, inv), p) for r in range(m-2, m+1)]
    h = tuple(len(g)-1 for g in gs)
    assert pow(p-3, m, p) == p-1 and evaluate(gs[2], p-3, p) == 0
    shortfall = (m-2)//2 + (m-1)//2 - h[0] - h[1]
    gap = shortfall - (h[2]-2)
    assert gap == m-sum(h) >= 0
    rows.append((p, m, *h, shortfall, gap))

    if p <= 101 or gap == 0:
        roots = [[] for _ in gs]
        for c in range(1, p):
            if pow(c, m, p) != p-1:
                continue
            tail = list(values(c, p))[-3:]
            hits = [i for i in range(3) if tail[i] == 0]
            assert hits == [i for i, g in enumerate(gs) if evaluate(g, c, p) == 0]
            assert len(hits) <= 1
            for i in hits:
                roots[i].append(c)
        assert tuple(map(len, roots)) == h
        if gap == 0:
            print("COUNTEREXAMPLE p, root lists in rank order:", p, roots, flush=True)

print("row = (p, m, h[m-2], h[m-1], h[m], combined preceding shortfall, uncovered)")
print("p=5 (trio lacks degree capacity):", rows[0])
finalists = set()
for lo, hi in [(5, 64), (64, 256), (256, 1024), (1024, 2048),
               (2048, 4096), (4096, 8192)]:
    band = [x for x in rows if lo < x[0] <= hi]
    best = min(band, key=lambda x: (Fraction(x[-1], x[1]), x[0]))
    closest = min(band, key=lambda x: (x[-1], x[0]))
    finalists.add(best[0])
    print((lo, hi), "primes", len(band), "covers", sum(x[-1]==0 for x in band),
          "min relative gap", best, "min absolute gap", closest,
          "max preceding hits", max(x[2]+x[3] for x in band),
          "total hits / total nonresidues", (sum(sum(x[2:5]) for x in band),
                                              sum(x[1] for x in band)), flush=True)

for p in sorted(finalists):
    m = (p-1)//2
    for c in range(2, p):
        if pow(c, m, p) != p-1:
            continue
        w = 1
        tail = []
        for r, q in enumerate(values(c, p)):
            w = w*q % p
            if not w:
                break
            if r >= m-2:
                tail.append(q)
        if w:
            print("finalist all-rank witness (p,c,top three Q values,W):", (p,c,tail,w))
            break
    else:
        print("ALL-RANK COVER at finalist", p,
              [(c, next(r for r,q in enumerate(values(c,p)) if not q))
               for c in range(1,p) if pow(c,m,p)==p-1])
```
