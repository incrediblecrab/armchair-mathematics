```python
import gzip
import json
import math
import time
from collections import Counter
from functools import cache
from pathlib import Path

import numpy as np
import sympy as sp

start = time.monotonic()

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

@cache
def pm(rho, nu):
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
        total += (-1)**sum(c < v < b for v in beta)*character(child, rho[1:])
    return total

def numerators(n):
    ps = parts(n, n)
    fac = math.factorial(n)
    M = sp.Matrix([[pm(rho, nu) for rho in ps] for nu in ps])
    inv = fac*M.inv()
    assert all(v.is_Integer for v in inv)
    inv = [[(i, int(a)) for i, a in enumerate(row) if a] for row in inv.tolist()]
    chars = [[(i, a) for i, rho in enumerate(ps) if (a := character(lam, rho))]
             for lam in ps]
    masks = [[] for _ in range(n+1)]
    for s in range(1 << n):
        masks[s.bit_count()].append(s)
    index = np.empty(1 << n, dtype=np.int32)
    for row in masks:
        index[row] = np.arange(len(row))
    groups = {}
    for s in range(2, n+1):
        for k in range(1, s//2+1):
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
    pop = np.array([s.bit_count() for s in range(1 << n)], dtype=np.int32)
    bits = (2**n * fac**2).bit_length()+2
    B = 1 << bits
    allmask = np.arange(1 << n, dtype=np.int32)
    for mu in ps:
        cells = [(r, c) for r in reversed(range(len(mu))) for c in range(mu[r])]
        Q = sum(v*(v-1)//2 for v in mu)
        L = sum(i*v for i, v in enumerate(mu))
        W = Q+1
        rowbits = bits*W
        costs = []
        for i, (r, c) in enumerate(cells):
            attacks = sum(1 << j for j, (a, b) in enumerate(cells)
                          if (a == r and b > c) or (a == r-1 and b < c))
            z = pop[allmask & attacks]
            if r:
                south = cells.index((r-1, c))
                leg = sum(v > c for v in mu[r+1:])
                z = z + ((allmask >> south) & 1)*(W*(leg+1)-(mu[r]-1-c))
            costs.append(z)
        shifts = {}
        for key, (p, d, idx) in groups.items():
            sh = np.zeros_like(p)
            for i, z in enumerate(costs):
                sh += ((d >> i) & 1)*z[p]
            shifts[key] = (idx, sh*bits)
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
            rev = 0
            for b in range(L+1):
                rev = (rev << rowbits) + (h & mask)
                h >>= rowbits
            assert h == 0
            hmon.append(rev)
        jp = []
        for rho, row in zip(ps, inv):
            x = sum(a*hmon[i] for i, a in row)
            for r in rho:
                x -= x << (r*rowbits)
            jp.append(x)
        for lam, row in zip(ps, chars):
            x, rem = divmod(sum(a*jp[i] for i, a in row), fac)
            assert rem == 0
            if mu == lam:
                hook = 1
                for r, c in cells:
                    a = mu[r]-1-c
                    ell = sum(v > c for v in mu[r+1:])
                    hook *= 1-(1 << (bits*a+rowbits*(ell+1)))
                assert hook == x
                continue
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
            if terms:
                yield mu, lam, terms

def test(n, mu, lam, terms):
    Q = max(a for a, b, c in terms)
    R = max(b for a, b, c in terms)
    M = max(2*R+2, 2*n+3)
    # Evaluate u^Q C_d in signed radix B. The nonattacking filling formula
    # (second paper, Eq. 13) supplies n factors divisible by 1-u termwise.
    # The formal (1-u)^(-n) series bounds all quotient digits in absolute value.
    norm = sum(abs(c) for a, b, c in terms)
    bound = (norm * math.comb(Q+R*(M+R)+n, n)) << R
    width = (bound.bit_length()+2+7)//8
    bits = 8*width
    B = 1 << bits
    denom = (1-B)**n
    f = [0]*(R+1)
    for a, b, c in terms:
        f[b] += c << (bits*(Q-a+n))
    def direct(d):
        x = sum(v << (bits*b*d) for b, v in enumerate(f) if v)
        quotient, rem = divmod(x, denom)
        assert not rem, (mu, lam, d)
        return quotient

    guard = int.from_bytes((b"\0"*(width-1) + b"\x80")*(Q+R*M+1), "little")
    def negative(z):
        biased = z + guard
        bad = guard & ~biased
        if bad:
            i = ((bad & -bad).bit_length()-1)//bits
            c = ((biased >> (bits*i)) & (B-1)) - B//2
            assert c < 0
            return i-Q, c

    C = [direct(d) for d in range(R+1)]
    v = C[:]
    A = []
    first = None
    for j in range(R+1):
        A.append(v[0])
        w = negative(v[0])
        if w is not None and first is None:
            first = (j, *w)
        v = [v[i+1] - (v[i] << (bits*j)) for i in range(len(v)-1)]
    assert A[-1] != 0
    if R > n:
        assert negative(A[-1]) is not None
    if first is None:
        return R, M, None, None

    # q-Pascal: E G_i = u^i G_i + G_{i-1}, G_i(d)=[d choose i]_u.
    # Start with A and advance its differences to evaluate the exact expansion.
    v = A
    for d in range(1, M+1):
        v = [(z << (bits*j)) + (v[j+1] if j < R else 0)
             for j, z in enumerate(v)]
        if d <= R:
            assert v[0] == C[d]
        if d == M:
            assert v[0] == direct(d)
        w = negative(v[0])
        if w is not None:
            assert v[0] == direct(d)
            return R, M, first, (d, -w[0], w[1])
    return R, M, first, None

total = Counter()
first_seen = False
for n in range(1, 12):
    # Runs may have isolated filesystems; reconstruct Eq. (2.3)-(2.4) if needed.
    path = Path("wilson-gaussian-ofygi4qd") / f"n{n}.json.gz"
    if path.is_file():
        with gzip.open(path, "rt") as fp:
            rows = json.load(fp)
    else:
        rows = numerators(n)
    stats = Counter()
    exceptions = []
    dmax = 0
    for mu, lam, terms in rows:
        R, M, bad, actual = test(n, mu, lam, terms)
        stats["nonzero"] += 1
        stats["R_not_n_plus_nmu"] += R != n+sum(i*v for i,v in enumerate(mu))
        if (bad is None) != (len(mu) == 1):
            exceptions.append((mu, lam, bad))
        if bad is None:
            stats["certified"] += 1
        else:
            stats["failed"] += 1
            stats["C_checked"] += M
            stats["new_vs_log"] += M if n == 11 else M-n-2
            dmax = max(dmax, M)
            if not first_seen:
                print("FIRST BASIS OBSTRUCTION: mu, lambda, R, (j,u exponent,coeff),"
                      " numerator triples:", mu, lam, R, bad, terms, flush=True)
                first_seen = True
            if actual:
                print("WILSON COUNTEREXAMPLE: mu, lambda, (d,q exponent,coeff),"
                      " numerator triples:", mu, lam, actual, terms, flush=True)
                raise SystemExit
    total.update(stats)
    print("n", n, dict(stats), "max d on failed pairs", dmax,
          "exceptions to certified iff one-row", exceptions,
          "elapsed", round(time.monotonic()-start, 1), flush=True)
print("TOTAL", dict(total), flush=True)
```
