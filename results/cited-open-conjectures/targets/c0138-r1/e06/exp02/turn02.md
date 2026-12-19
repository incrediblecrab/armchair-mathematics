```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic
import numpy as np

START, END, CUTOFF = 3_000_000, 300_000_000, 32

def iroot(x, n):
    lo, hi = 0, 1 << ((x.bit_length() + n - 1) // n)
    while hi - lo > 1:
        t = (lo + hi) // 2
        if t**n <= x:
            lo = t
        else:
            hi = t
    return lo

def inspect(m, a, b, q, A, B, stats, best):
    C, J = abs(A), abs(B)
    swap = C < J
    D, n = (J, C) if swap else (C, J)
    w0, z0, w, z = 0, 1, 1, 0
    directions = [(0, 1, D)]
    while n:
        directions.append((w, z, n))
        t, r = divmod(D, n)
        D, n = n, r
        w0, w, z0, z = w, t*w+w0, z, t*z+z0
    for w, z, h in directions:
        U, V = (z, w) if swap else (w, z)
        k = U*U + m*V*V
        if k < 2 or isqrt(k)**2 == k:
            continue
        top, bot = q**8, m**12 * h**24 * k**7
        if top << (4*CUTOFF) <= bot:
            continue
        stats[2] += 1
        stats[3] += top > bot
        u = U if A > 0 else -U
        v = -V if B > 0 else V
        x = A*u - m*B*v
        assert abs(A*v+B*u) == h and x*x + m*h*h == k*q**4
        p = isqrt(x)
        data = (m,a,b,u,v,q,k,h,x,p)
        def record(key, n, d):
            old = best.get(key)
            if old is None or n*old[1] > d*old[0]:
                best[key] = (n,d,data)
        record("norm_bound_fourth_power", top, bot)
        if p*p != x:
            continue
        stats[4] += 1
        if gcd(p,k*q) != 1:
            continue
        stats[5] += 1
        P = m*h*h*p*k*q
        num, den = p**5, (m*h*h*k*q)**3
        assert p**8 * den == num * P**3
        record("eligible_square_score", num, den)
        t = (-pow(p,-1,q)) % q
        r = (p*t+1)//q
        conv = k*(q+t)**4 < (p+r)**4
        if conv:
            stats[6] += 1
            record("convergent_score", num, den)
        if num > den:
            assert conv
            stats[7] += 1
            print("WIN", data, "P", P, "M^2-P^3", p**8-P**3, flush=True)

def slab(m, lo, hi, stats, best):
    # For U = q²/(m³ h⁶ k^(7/4)) > 2^-CUTOFF, w <= W and h <= H.
    # Here w is the denominator of the direction, so k >= w².
    W = iroot(((hi**4) << (2*CUTOFF)) // m**6, 7)
    H = iroot(((hi**2) << CUTOFF) // m**3, 6)
    # D = max(|A|,|B|) > lo²/2. In particular 2*w*h < D:
    # strict Legendre puts every such direction on the Euclidean list.
    T = lo**2 // (2*W) - H
    assert T > H and hi**2 < 2**63
    bvals = np.arange(1, isqrt(hi//m)+1, dtype=np.int64)
    mb2 = m*bvals*bvals
    astep = 2 if m == 2 else 1
    avals = np.arange(1, isqrt(hi)+1, astep, dtype=np.int64)
    rows = max(1, 196608 // len(bvals))
    for j in range(0,len(avals),rows):
        aa = avals[j:j+rows]
        norms = aa[:,None]**2 + mb2
        mask = (norms > lo) & (norms <= hi) & ((norms & 1) != 0)
        if m == 1:
            mask &= bvals <= aa[:,None]
        i, l = np.nonzero(mask)
        a, b, q = aa[i], bvals[l], norms[i,l]
        ok = np.gcd(a,b) == 1
        a, b, q = a[ok], b[ok], q[ok]
        stats[0] += len(q)
        e, f = a*a-m*b*b, 2*a*b
        A, B = e*e-m*f*f, 2*e*f
        C, J = np.abs(A), np.abs(B)
        D, n = np.maximum(C,J), np.minimum(C,J)
        flagged = (n > 0) & (n <= H)
        ix = np.flatnonzero(n >= T)
        prev, cur = D[ix], n[ix]
        # Consecutive Euclidean remainders satisfy D=w*r_prev+w_prev*h.
        # If r_prev<T and h<=H, then w<=W is impossible. Thus we can
        # stop early, without ever forming large convergent numerators.
        while len(ix):
            rem = prev % cur
            hit = (rem > 0) & (rem <= H)
            flagged[ix[hit]] = True
            keep = rem >= T
            ix, prev, cur = ix[keep], cur[keep], rem[keep]
        hits = np.flatnonzero(flagged)
        stats[1] += len(hits)
        for t in hits:
            inspect(m, int(a[t]), int(b[t]), int(q[t]), int(A[t]), int(B[t]),
                    stats, best)

stats = {m: [0]*8 for m in (1,2)}
best = {m: {} for m in (1,2)}
start = monotonic()
lo = START
while lo < END:
    hi = min(2*lo, END)
    for m in (1,2):
        slab(m, lo, hi, stats[m], best[m])
        print("cumulative interval", (START,hi), "m", m,
              "pairs,flagged,U>2^-32,U>1,squares,coprime,convergents,wins",
              stats[m], "seconds", round(monotonic()-start,1), flush=True)
        for key,(n,d,data) in best[m].items():
            print(key, Fraction(n,d), "(m,a,b,u,v,q,k,h,x,isqrt(x))", data,
                  flush=True)
    lo = hi
```
