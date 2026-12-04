```python
from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from time import monotonic
import numpy as np

start = monotonic()
LOW, HIGH, STEP = 2_000_000, 1_000_000_000, 200_000
M = 1024
def b(m):
    h = m // 2
    return h * (3*h + (1 if m % 2 else -1)) // 2
B = [b(m)+1 for m in range(M+1)]
assert all(8*B[m] < 3*m*m for m in range(5, M+1))
assert all(B[m] <= 4*((m-1)//2)**2 and B[m] <= 23*((m-1)//4)**2
           for m in range(5, M+1))

# A periodic index sieve. For p not dividing q, changing a translates the
# square-index pattern mod p^e, and multiplying q by a unit square preserves it.
# For odd p dividing q omit the constraint. For even q, unit square terms
# must be 1 mod 8, forcing one index class mod 8/gcd(8,q).
def wheel():
    mods = (64, 9, 5, 7, 11)
    period = prod(mods)
    n = np.arange(period)
    key = np.zeros(period, dtype=np.int32)
    choices = []
    for P, p in zip(mods, (2, 3, 5, 7, 11)):
        qr = {j*j % P for j in range(P)}
        squares_p = {j*j % p for j in range(p)}
        nonsquare = next((j for j in range(2, p) if j not in squares_p), None)
        patterns, ids, local = [], {}, []
        for u in range(P):
            if u % p == 0:
                h = 8//gcd(8, u) if p == 2 else 1
                A = tuple(j == 0 for j in range(h))
            else:
                c = u % 8 if p == 2 else (1 if u % p in squares_p else nonsquare)
                A = tuple(c*j % P in qr for j in range(P))
            if A not in ids:
                ids[A] = len(patterns)
                patterns.append(np.array(A, dtype=bool))
            local.append(ids[A])
        key = key*len(patterns) + np.array(local, dtype=np.int32)[n % P]
        choices.append(patterns)

    ok = np.zeros((prod(map(len, choices)), M+1), dtype=bool)
    ranks = np.arange(5, M+1)
    for k, masks in enumerate(product(*choices)):
        T = prod(map(len, masks))
        keep = np.ones(T, dtype=bool)
        for A in masks:
            keep &= A[n[:T] % len(A)]
        R = np.flatnonzero(keep)
        E = np.concatenate((R, R+T))
        h = len(R)
        delta = np.array([int((E[s:s+h]-R).min()) for s in range(min(h, M))])
        W = (ranks-1)//h*T + delta[(ranks-1) % h]
        ok[k, 5:] = W <= B[5:]
    return key, ok

key, ok = wheel()
assert ok[key[120], 5] and ok[key[120], 8]
first = np.where(ok.any(axis=1), ok.argmax(axis=1), M+1)

sieve = np.ones(isqrt(HIGH)+1, dtype=bool)
sieve[:2] = False
for p in range(2, isqrt(len(sieve)-1)+1):
    if sieve[p]:
        sieve[p*p::p] = False
primes = np.flatnonzero(sieve).tolist()

def factors(n):
    F = []
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            v = p
            n //= p
            while n % p == 0:
                v *= p
                n //= p
            F.append((p, v))
    if n > 1:
        F.append((n, n))
    return F

def divisors(F):
    D = [1]
    for p, v in F:
        old = D[:]
        w = p
        while w <= v:
            D.extend(d*w for d in old)
            w *= p
    return sorted(D)

@lru_cache(None)
def small_divs(j):
    return divisors(factors(j))

def unity(F):
    U, d = [0], 1
    for p, v in F:
        V = ([1] if v == 2 else [1, v-1] if p != 2 or v == 4
             else [1, v//2-1, v//2+1, v-1])
        inv = pow(d, -1, v)
        U = [u+d*((z-u)*inv % v) for u in U for z in V]
        d *= v
    return U

# In this entire extension K=1: at most eight distinct odd primes can
# divide q, hence r<=1024 and 8q>=12r^2 for q>LOW.
assert prod(primes[1:10]) > HIGH and 8*LOW >= 12*M*M

def rank_candidates(lo, hi):
    Q = np.arange(lo, hi, dtype=np.int64)
    two = Q & -Q
    rem = Q//two
    r = np.where(two >= 8, 4, np.where(two >= 4, 2, 1)).astype(np.int32)
    # D[i] records divisors with at most 2^i unit roots; zero is unused.
    D = [np.minimum(two, 2), np.where(two >= 4, 4, 0),
         np.where(two >= 8, two, 0), np.zeros_like(Q), np.zeros_like(Q)]
    for p in primes[1:]:
        if p*p >= hi:
            break
        off = (-lo) % p
        sl = slice(off, None, p)
        v = np.full(rem[sl].size, p, dtype=np.int64)
        w = p*p
        while w < hi:
            off_w = (-lo) % w
            if off_w < len(Q):
                v[(off_w-off)//p::w//p] *= p
            w *= p
        rem[sl] //= v
        r[sl] *= 2
        for i in range(4, 0, -1):
            np.maximum(D[i][sl], D[i-1][sl]*v, out=D[i][sl])
    r *= 1 + (rem > 1)
    for i in range(4, 0, -1):
        np.maximum(D[i], D[i-1]*rem, out=D[i])
    assert int(r.max()) <= M
    sig = key[Q % len(key)]
    I = np.flatnonzero((r >= first[sig]) & (D[1]**2 <= 4*Q) & (D[2]**2 <= 23*Q))
    C = {}
    lo_m = 5
    while I.size:
        I = I[r[I] >= lo_m]
        if not I.size:
            break
        hi_m = 2*(lo_m-1)
        def lower(J, m):
            L = D[0][J]*(m-1)
            for i in range(1, 5):
                np.maximum(L, D[i][J]*((m-1) >> i), out=L)
            return np.minimum(L, 1 << 31)
        L = lower(I, lo_m)
        J = I[L*(L+2) <= Q[I]*B[hi_m]]
        if J.size:
            for m in range(lo_m, hi_m+1):
                V = J[ok[sig[J], m]]
                if V.size:
                    L = lower(V, m)
                    take = L*(L+2) <= Q[V]*B[m]
                    for j, ell in zip(V[take].tolist(), L[take].tolist()):
                        C.setdefault(lo+j, []).append((m, ell))
        lo_m = hi_m+1
    return C

def inspect(q, ranks):
    F = factors(q)
    dq = divisors(F)
    J = max(b(m)//(m-2) for m, L in ranks)
    # If t=y-x>=L and y²-x²<=qB, then y<=(qB/L+L)/2
    # because (qB/t+t) decreases up to sqrt(qB).
    Y = min(2*q-1, max((q*B[m]+L*L)//(2*L) for m, L in ranks))
    edges = {}
    for j in range(1, J+1):
        t = q*j
        if t % 4 == 2 or (q % 2 == 0 and t % 8) or Y*Y < t:
            continue
        emin, emax = Y-isqrt(Y*Y-t), isqrt(t-1)
        for h in small_divs(j):
            left = bisect_left(dq, (emin+h-1)//h)
            right = bisect_right(dq, emax//h)
            for d in dq[left:right]:
                e = h*d
                f = t//e
                if (f-e) % 2:
                    continue
                x = (f-e)//2
                if gcd(x, q) == 1:
                    edges.setdefault(x*x % q, set()).add((x, j))

    checked = 0
    near = []
    U = None
    for E in edges.values():
        if len(E) < 2:
            continue
        Z = sorted(x for x, j in E)
        if all((v-u)*(v+u) > q*B[ranks[-1][0]] for u, v in zip(Z, Z[1:])):
            continue
        checked += 1
        if U is None:
            U = unity(F)
        R = sorted((Z[0]*t) % q for t in U)
        S = [x*x for x in R] + [(x+q)**2 for x in R]
        for m, L in ranks:
            for i, x in enumerate(R):
                d = S[i+m-1] - S[i]
                if d > q*B[m]:
                    continue
                W, rem = divmod(d, q)
                assert rem == 0
                y = isqrt(S[i+m-1])
                near.append((m, q, x, y, W, W-b(m)))
                if W < b(m):
                    N, a = b(m), x*x
                    def indices(a, q):
                        return [i for i in range(N) if isqrt(a+i*q)**2 == a+i*q]
                    I, H = indices(a, q), indices(1, 24)
                    assert len(I) >= m and len(H) == m-1
                    print("HIT", dict(q=q, a=a, N=N, m=m, W=W,
                                      indices=I, benchmark=H), flush=True)
                    raise SystemExit
    return checked, near

active = checked = 0
near = []
for lo in range(LOW+1, HIGH+1, STEP):
    hi = min(lo+STEP, HIGH+1)
    C = rank_candidates(lo, hi)
    active += len(C)
    for q, ranks in C.items():
        count, records = inspect(q, ranks)
        checked += count
        near.extend(records)
    elapsed = monotonic()-start
    if (hi-1) % 10_000_000 == 0 or elapsed >= 240 or hi == HIGH+1:
        print("NO STRICT HIT", dict(extension_from=LOW+1, through=hi-1,
              active=active, checked_buckets=checked, near_count=len(near),
              near_examples=near[:8], seconds=round(elapsed, 2)), flush=True)
    if elapsed >= 240:
        break
```
