```python
from array import array
from functools import lru_cache
from math import gcd, isqrt
from time import monotonic

@lru_cache(None)
def b(m):
    h = m // 2
    return h * (3*h + (1 if m % 2 else -1)) // 2

def sweep(limit=2_000_000):
    start = monotonic()
    spf = array("I", [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not spf[p]:
            for n in range(p*p, limit + 1, p):
                if not spf[n]:
                    spf[n] = p

    def factors(n):
        F = []
        while n > 1:
            p = spf[n] or n
            v = p
            n //= p
            while n % p == 0:
                v *= p
                n //= p
            F.append((p, v))
        return F

    def divisors(F):
        D = [1]
        for p, v in F:
            old = D[:]
            w = p
            while w <= v:
                D.extend(d*w for d in old)
                w *= p
        return D

    @lru_cache(None)
    def small_divisors(j):
        return divisors(factors(j))

    def unity_roots(F):
        U, M = [0], 1
        for p, v in F:
            V = ([1] if v == 2 else [1, v-1] if p != 2 or v == 4
                 else [1, v//2-1, v//2+1, v-1])
            inv = pow(M, -1, v)
            U = [u + M*((z-u)*inv % v) for u in U for z in V]
            M *= v
        return U

    active = checked_buckets = ties = within_one = 0
    longest = None
    for q in range(2, limit + 1):
        if q == 24:
            continue
        F = factors(q)
        two = F[0][1] if F[0][0] == 2 else 1
        A = [1]
        for v in sorted((v for p, v in F if p != 2), reverse=True):
            A.append(A[-1]*v)
        opts = [(0, min(two, 2))]
        if two >= 4:
            opts.append((1, 4))
        if two >= 8:
            opts.append((2, two))

        # D[i] is the largest divisor d of q with exactly 2**i unit roots of 1.
        D = [0] * (len(A) + opts[-1][0])
        for shift, v in opts:
            for i, a in enumerate(A, shift):
                D[i] = max(D[i], a*v)
        r = 1 << (len(D)-1)
        assert D[-1] == q and 8*q > 3*r*r
        K = 1
        while 8*q*K*K < 3*r*r*(K+1)**2:
            K += 1

        # Test even W <= b_m+1: b_m+1 < 3m²/8 for every m >= 5.
        # Modulo each d, a window of m roots has y-x >= floor((m-1)/r(d))*d.
        def span_lb(m):
            L = max(((m-1) >> i)*d for i, d in enumerate(D))
            return L*(L+2)  # x >= 1

        ranks = []
        lo = 5
        while lo <= K*r:
            hi = min(2*(lo-1), K*r)
            if span_lb(lo) <= q*(b(hi)+1):
                ranks.extend(m for m in range(lo, hi+1)
                             if span_lb(m) <= q*(b(m)+1))
            lo = hi + 1

        if ranks:
            active += 1
            B = b(ranks[-1])+1
            # At least two adjacent index gaps are <= floor((B_m-1)/(m-2)):
            # otherwise their sum is >= 1+(m-2)*(floor((B_m-1)/(m-2))+1).
            J = max(b(m)//(m-2) for m in ranks)
            pairs = {}
            dq = divisors(F)
            for j in range(1, J+1):
                t = q*j
                if t % 4 == 2 or (two > 1 and t % 8):
                    continue
                # Every pair arises from (v-u)(v+u)=q*j.
                for e2 in small_divisors(j):
                    for e1 in dq:
                        e = e1*e2
                        if e*e >= t:
                            continue
                        f = t//e  # e1|q and e2|j
                        if (f-e) % 2:
                            continue
                        u = (f-e)//2
                        if u+e >= (K+1)*q or gcd(u, q) != 1:
                            continue
                        pairs.setdefault(u*u % q, set()).add((u, j))

            U = None
            for edges in pairs.values():
                if len(edges) < 2:
                    continue
                Z = sorted(u for u, j in edges)
                if not any((v-u)*(v+u) <= q*B for u, v in zip(Z, Z[1:])):
                    continue
                if U is None:
                    U = unity_roots(F)
                    assert len(U) == r
                checked_buckets += 1
                R = sorted((Z[0]*t) % q for t in U)
                S = [(x+h*q)**2 for h in range(K+1) for x in R]
                for m in ranks:
                    threshold = q*(b(m)+1)
                    for i, x in enumerate(R):
                        d = S[i+m-1]-S[i]
                        if d > threshold:
                            continue
                        W, rem = divmod(d, q)
                        assert rem == 0
                        y = isqrt(S[i+m-1])
                        gap = W-b(m)
                        if gap < 0:
                            N, a = b(m), x*x
                            def indices(a, q):
                                return [n for n in range(N)
                                        if isqrt(a+q*n)**2 == a+q*n]
                            I, H = indices(a, q), indices(1, 24)
                            assert len(I) >= m and len(H) == m-1
                            print("HIT", dict(q=q, a=a, N=N, m=m, x=x, y=y,
                                             W=W, indices=I, benchmark=H), flush=True)
                            return
                        ties += (gap == 0)
                        within_one += 1
                        if longest is None or m > longest[0]:
                            longest = (m, q, x, y, W, gap)

        if q % 1000 == 0:
            elapsed = monotonic()-start
            if q in (10_000, 60_000) or q % 250_000 == 0 or elapsed >= 245 or q == limit:
                print("NO STRICT HIT", dict(through=q, active_moduli=active,
                      checked_buckets=checked_buckets, ties=ties,
                      windows_with_gap_le_one=within_one,
                      longest_m_q_x_y_W_gap=longest, seconds=round(elapsed, 2)), flush=True)
            if elapsed >= 245:
                return

sweep()
```
