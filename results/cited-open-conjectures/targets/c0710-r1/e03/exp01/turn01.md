```python
from math import gcd, isqrt
from functools import cache
from collections import Counter
import numpy as np
from sympy import factorint

# A = D^2, B = 4uv(v-u)(ku-iv) give 1 + nt = (A+nB)/D^2.
# The sieve only rejects nonsquares; every retained block is checked with isqrt.
primes = (97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157)
blocks = {}

def farey_band(lo, hi):
    U = np.empty(hi*(hi-1)//2, dtype=np.uint16)
    V = np.empty_like(U)
    a, b, c, d, n = 0, 1, 1, hi, 0
    while c < d:
        if d > lo:
            U[n], V[n] = c, d
            n += 1
        h = (hi+b)//d
        a, b, c, d = c, d, h*c-a, h*d-b
    return U[:n], V[:n]

def boundary(U, V, k, i, upper):
    l, h = 0, len(U)
    while l < h:
        m = (l+h)//2
        u, v = int(U[m]), int(V[m])
        past = k*u*u >= i*v*v if upper else k*u > i*v
        if past:
            h = m
        else:
            l = m+1
    return l

def search(lo, hi):
    U, V = farey_band(lo, hi)
    residues = []
    for p in primes:
        inv = np.array([0]+[pow(v, -1, p) for v in range(1, p)], dtype=np.uint16)
        d = V % p
        r = ((U % p)*inv[d] % p).astype(np.uint8)
        r[d == 0] = p
        residues.append(r)

    attempts = exact_checks = 0
    before = len(blocks)
    for k in range(4, 19):
        for i in range(1, k-2):
            l = boundary(U, V, k, i, False)
            h = boundary(U, V, k, i, True)
            attempts += h-l
            # Bit j means index j can still be an additional square.
            js = [j for j in range(1, k) if j != i]
            tables = []
            for p in primes:
                r = np.arange(p, dtype=np.int64)
                A = ((i-k*r*r) % p)**2 % p
                B = 4*r*(1-r)*(k*r-i) % p
                square = np.zeros(p, dtype=bool)
                square[r*r % p] = True
                tab = np.zeros(p+1, dtype=np.uint32)
                for j in js:
                    tab[:p] |= square[(A+j*B) % p].astype(np.uint32) << j
                tab[p] = sum(1 << j for j in js)
                tables.append(tab)

            for start in range(l, h, 131072):
                sl = slice(start, min(start+131072, h))
                mask = tables[0][residues[0][sl]]
                for j in range(1, 6):
                    mask &= tables[j][residues[j][sl]]
                ix = np.flatnonzero(mask & (mask-np.uint32(1)))
                mask = mask[ix]
                ix += start
                for j in range(6, len(primes)):
                    mask &= tables[j][residues[j][ix]]
                ix = ix[(mask & (mask-np.uint32(1))) != 0]
                exact_checks += len(ix)
                for pos in ix:
                    u, v = int(U[pos]), int(V[pos])
                    D = i*v*v-k*u*u
                    A, B = D*D, 4*u*v*(v-u)*(k*u-i*v)
                    hits = [n for n in range(k+1) if isqrt(A+n*B)**2 == A+n*B]
                    assert {0, i, k}.issubset(hits)
                    if len(hits) >= 5:
                        g = gcd(A, B)
                        key = (k, B//g, A//g)
                        witness = (v, i, u)
                        if key not in blocks or witness < blocks[key]:
                            blocks[key] = witness

    print("denominator band", (lo+1, hi), "admissible (k,i,s)", attempts,
          "after sieve", exact_checks, "new distinct (k,t)", len(blocks)-before,
          "cumulative blocks", len(blocks), flush=True)

@cache
def outside_prior_sweep(q):
    if q <= 100000:
        return False
    R = 1
    for p, e in factorint(q).items():
        R *= 2 if p != 2 else 1 << min(e-1, 2)
    return q > 512*R*R

def summarize(height):
    hist = Counter()
    best = {}
    wins = windows = missed_windows = max_q = 0
    cert = None
    for (k, num, den), (v, i, u) in sorted(blocks.items()):
        # Multiply 1+n*num/den by den^2, a common square.
        A, B = den*den, num*den
        hits = {}
        for n in range(k-56, 57):
            x = A+n*B
            if x >= 0 and isqrt(x)**2 == x:
                hits[n] = isqrt(x)
        assert sum(0 <= n <= k for n in hits) >= 5
        peak = 0
        for w in range(k-56, 1):
            ns = tuple(n for n in hits if w <= n <= w+56)
            roots = tuple(hits[n] for n in ns)
            m = len(ns)
            peak = max(peak, m)
            windows += 1
            g = gcd(*roots)
            xs = tuple(x//g for x in roots)
            G = gcd(*(x*x-xs[0]**2 for x in xs[1:]))
            max_q = max(max_q, G)
            outside = outside_prior_sweep(G)
            missed_windows += outside
            for label in (("all", "outside") if outside else ("all",)):
                rank = (-m, den, num, abs(w), k)
                if label not in best or rank < best[label][0]:
                    best[label] = (rank, dict(m=m, k=k, i=i, slope=(u,v),
                        t=(num,den), window_start=w, indices=ns,
                        primitive_roots=xs, G=G))
            if m >= 13:
                wins += 1
                if cert is None:
                    rs = xs[:13]
                    gg = gcd(*rs)
                    rs = tuple(x//gg for x in rs)
                    a = rs[0]**2
                    q = gcd(*(x*x-a for x in rs[1:]))
                    S = (rs[-1]**2-a)//q
                    indices = [j for j in range(57) if isqrt(a+j*q)**2 == a+j*q]
                    assert S <= 56 and len(indices) >= 13
                    cert = dict(N=57, a=a, q=q, roots=rs, S=S, square_indices=indices)
        hist[peak] += 1
    print("height", height, "block histogram by best 57-term count", sorted(hist.items()),
          "windows", windows, "windows outside prior sweep", missed_windows,
          "largest primitive G", max_q, "winning windows", wins, flush=True)
    for label, (_, example) in best.items():
        print("best", label, example)
    print("counterexample certificate", cert, flush=True)

print("benchmark square indices through index 57:",
      [n for n in range(58) if isqrt(1+24*n)**2 == 1+24*n], flush=True)
search(0, 512)
summarize(512)
search(512, 4096)
summarize(4096)
```
