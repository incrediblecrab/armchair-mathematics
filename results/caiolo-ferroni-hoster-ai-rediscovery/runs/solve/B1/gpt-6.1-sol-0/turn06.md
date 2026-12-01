```python
from math import comb
from functools import lru_cache
import time
import numpy as np
import sympy as sp

x = sp.symbols("x")

@lru_cache(None)
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    k = min(k, n-k)
    u = v = 1
    for j in range(k):
        u *= q**(n-j)-1
        v *= q**(k-j)-1
    return u//v

def coalesced_flags(q, a, b, t, N):
    r = a+t
    @lru_cache(None)
    def alpha(d, n, S):
        if not S:
            return 1
        s = S.bit_length()
        return sum(
            gaussian(d, i, q)*comb(n, s-i)*alpha(i, s-i, S^(1 << (s-1)))
            for i in range(max(0, s-n), min(d, s)+1)
        )
    blocks = q**(b*(a-1))*comb(N, t)
    top = 1 << (r-2)
    return [
        alpha(a+b, N, S) +
        (blocks*(alpha(a, t, S^top)-alpha(a, t, S)) if S & top else 0)
        for S in range(1 << (r-1))
    ]

def gamma_dual(flags, r):
    beta = flags[:]
    for j in range(r-1):
        for S in range(1 << (r-1)):
            if S >> j & 1:
                beta[S] -= beta[S^(1 << j)]
    assert min(beta) >= 0
    full = (1 << (r-1))-1
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not S & (S << 1):
            g[S.bit_count()] += beta[full^S]
    return g

def from_gamma(g, d):
    H = [0]*(d+1)
    for i, c in enumerate(g):
        for j in range(d-2*i+1):
            H[i+j] += c*comb(d-2*i, j)
    return H

def check(g, label):
    roots = np.roots([float(c/max(g)) for c in g[::-1]])
    if any(abs(z.imag) > 1e-6*(1+abs(z.real)) or z.real > 1e-8 for z in roots):
        P = sp.Poly.from_list(g[::-1], x)
        count = P.count_roots(-sp.oo, 0)
        print("EXACT CHECK", label, "degree", P.degree(),
              "negative roots", count, flush=True)
        if count < P.degree():
            print("COUNTEREXAMPLE:", label, "\ngamma:", g, flush=True)
            return True
    return False

start = time.time()
found = False
tested = 0
for r in range(4, 12):
    for a in range(2, min(6, r)):
        t = r-a
        for b in sorted(set((a, 2*a))):
            for q in (2, 7, 97):
                for N in sorted(set((t, max(t, q**b//2), q**b))):
                    if N > q**b:
                        continue
                    F = coalesced_flags(q, a, b, t, N)
                    g = gamma_dual(F, r)
                    tested += 1
                    if check(g, (q, a, b, t, N)):
                        print("H:", from_gamma(g, r-1), flush=True)
                        found = True
                        break
                if found or time.time()-start > 260:
                    break
            if found or time.time()-start > 260:
                break
        if found or time.time()-start > 260:
            break
    print("rank", r, "tested", tested,
          "seconds", round(time.time()-start, 2), flush=True)
    if found or time.time()-start > 260:
        break
print("FOUND", found, "TOTAL", tested)
```
