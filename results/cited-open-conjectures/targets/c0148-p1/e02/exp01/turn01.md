```python
import gzip
import json
import math
import os
import tempfile
import time
from functools import cache

import numpy as np
import sympy as sp

start = time.monotonic()
out = tempfile.mkdtemp(prefix="wilson-gaussian-", dir=".")
print("Data directory:", out, flush=True)

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

@cache
def pm(rho, nu):
    # Coefficient of x^nu in p_rho; equal-sized bins are still distinct.
    if not rho:
        return int(not nu)
    a = rho[0]
    return sum(pm(rho[1:], tuple(sorted(
        (v for v in nu[:i] + (b-a,) + nu[i+1:] if v), reverse=True)))
        for i, b in enumerate(nu) if b >= a)

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    m = len(lam)
    beta = tuple(v+m-1-i for i, v in enumerate(lam))
    total = 0
    for i, b in enumerate(beta):
        c = b-rho[0]
        if c < 0 or c in beta:
            continue
        moved = sorted(beta[:i] + (c,) + beta[i+1:], reverse=True)
        child = tuple(x for j, v in enumerate(moved) if (x := v-m+1+j))
        sign = (-1)**sum(c < v < b for v in beta)
        total += sign*character(child, rho[1:])
    return total

def splits(n):
    masks = [[] for _ in range(n+1)]
    for s in range(1 << n):
        masks[s.bit_count()].append(s)
    index = np.empty(1 << n, dtype=np.int32)
    for row in masks:
        index[row] = np.arange(len(row))
    groups = {}
    for s in range(2, n+1):
        for k in range(1, s//2+1):
            # A noninitial color block k follows a block of size at least k.
            pvals, dvals = [], []
            for whole in masks[s]:
                d = whole
                while d:
                    if d.bit_count() == k:
                        pvals.append(whole ^ d)
                        dvals.append(d)
                    d = (d-1) & whole
            shape = (len(masks[s]), math.comb(s, k))
            p = np.array(pvals, dtype=np.int32).reshape(shape)
            d = np.array(dvals, dtype=np.int32).reshape(shape)
            groups[s,k] = p, d, index[p]
    return masks, groups

def compute(n):
    ps = parts(n, n)
    fac = math.factorial(n)
    M = sp.Matrix([[pm(rho, nu) for rho in ps] for nu in ps])
    inv = fac*M.inv()
    assert all(v.is_Integer for v in inv)
    inv = [[(i, int(a)) for i, a in enumerate(row) if a] for row in inv.tolist()]
    chars = [[(i, a) for i, rho in enumerate(ps) if (a := character(lam, rho))]
             for lam in ps]
    masks, groups = splits(n)
    pop = np.array([s.bit_count() for s in range(1 << n)], dtype=np.int32)
    # From HHL at squarefree content and Haiman positivity,
    # sum_eta f^eta ||[s_eta] Htilde||_1 = n!. Character magnitudes
    # are <= f^eta, so 2^n (n!)^2 bounds each signed J digit after plethysm.
    bits = (2**n * fac**2).bit_length()+2
    B = 1 << bits
    rows = []
    for mu in ps:
        cells = [(r, c) for r in reversed(range(len(mu))) for c in range(mu[r])]
        Q = sum(v*(v-1)//2 for v in mu)
        L = sum(i*v for i, v in enumerate(mu))
        W = Q+1
        rowbits = bits*W
        costs = []
        allmask = np.arange(1 << n, dtype=np.int32)
        for i, (r, c) in enumerate(cells):
            attacks = sum(1 << j for j, (a, b) in enumerate(cells)
                          if (a == r and b > c) or (a == r-1 and b < c))
            z = pop[allmask & attacks]
            if r:
                south = cells.index((r-1, c))
                leg = sum(v > c for v in mu[r+1:])
                arm = mu[r]-1-c
                z = z + ((allmask >> south) & 1)*(W*(leg+1)-arm)
            costs.append(z)
        shifts = {}
        for key, (p, d, idx) in groups.items():
            sh = np.zeros_like(p)
            for i, z in enumerate(costs):
                sh += ((d >> i) & 1)*z[p]
            shifts[key] = (idx, sh*bits)
        # Equation (2.3): add all cells bearing each successive distinct label.
        # Only inversions/descents from a new cell to an earlier label are new.
        dp = {}
        for s in range(1, n+1):
            for nu in parts(s, s):
                if len(nu) == 1:
                    dp[nu] = np.ones(len(masks[s]), dtype=object)
                else:
                    idx, sh = shifts[s,nu[-1]]
                    dp[nu] = np.left_shift(dp[nu[:-1]][idx], sh).sum(axis=1)
        hmon = []
        mask = (1 << rowbits)-1
        for nu in ps:
            h = int(dp[nu][0])
            if nu == (1,)*n:
                v = h
                check = 0
                while v:
                    check += v & (B-1)
                    v >>= bits
                assert check == fac
            rev = 0
            for b in range(L+1):
                rev = (rev << rowbits) + (h & mask)
                h >>= rowbits
            assert h == 0
            hmon.append(rev)
        # Equation (2.4): t^n(mu) Htilde[X(1-t);q,1/t].
        jp = []
        for rho, row in zip(ps, inv):
            x = sum(a*hmon[i] for i, a in row)
            for r in rho:
                x -= x << (r*rowbits)
            jp.append(x)
        for lam, row in zip(ps, chars):
            x, rem = divmod(sum(a*jp[i] for i, a in row), fac)
            assert rem == 0
            terms = []
            j = 0
            while x:
                c = x & (B-1)
                if c >= B//2:
                    c -= B
                if c:
                    terms.append((j % W, j//W, c))
                x = (x-c) >> bits
                j += 1
            assert j <= W*(L+n+1)
            if mu == lam:
                # Independent check against the diagonal hook product (1.1).
                hook = 1
                for r, c in cells:
                    a = mu[r]-1-c
                    ell = sum(v > c for v in mu[r+1:])
                    hook *= 1-(1 << (bits*a+rowbits*(ell+1)))
                assert hook == sum(v << (bits*(a+W*b)) for a,b,v in terms)
            elif terms:
                rows.append([mu, lam, terms])
    with gzip.open(os.path.join(out, f"n{n}.json.gz"), "wt") as f:
        json.dump(rows, f, separators=(",", ":"))
    print(n, "nonzero off-diagonal pairs:", len(rows),
          "max t-degree:", max((max(t[1] for t in r[2]) for r in rows), default=0),
          "elapsed seconds:", round(time.monotonic()-start, 1), flush=True)

for n in range(1, 12):
    compute(n)
```
