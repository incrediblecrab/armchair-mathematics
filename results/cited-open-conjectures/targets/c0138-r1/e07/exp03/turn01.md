```python
from math import gcd, isqrt

def scan():
    lo, hi = 100_000, 10_000_000
    B = 120  # Also count near misses with W = q^8/(h^24 k^7) > 2^-120.
    budget = (hi**8 << B) - 1

    def iroot(n, s):
        low, high = 0, 1 << ((n.bit_length() + s - 1) // s)
        while high - low > 1:
            m = (low + high) // 2
            if m**s <= n:
                low = m
            else:
                high = m
        return low

    K, H = iroot(budget, 7), iroot(budget, 24)
    # Write a=2^e*r, so q=a*t, C=a^4/4, D=t^4. A candidate has
    # max(C,D) <= min(C,D)*K + H, hence max(a,t) <= L*min(a,t).
    L = iroot(4 * (K + H), 4) + 1
    assert (16**7 << B) < lo**20
    # Thus even the relaxed filter implies 16*h^2*k < q^4:
    # (h^2*k)^7 <= h^24*k^7. Since CD=q^4/4, either 2hu<D
    # or 2hv<C. Legendre applies in one orientation, and the positive
    # convergents of reciprocal rationals are reciprocals of each other.

    stats = [[0] * 5 for _ in range(2)]
    labels = ["all", "nonsquare_k", "square_midpoint_after_nonsquare_k",
              "also_coprime", "wins"]
    splits = 0
    best = None
    hpow = [h**24 for h in range(H + 1)]
    top_a = isqrt(hi * L)
    print("B,K,H,L,top_a", B, K, H, L, top_a, flush=True)

    for a in range(2, top_a + 1, 2):
        C = a**4 // 4
        low = max(lo // a + 1, (a + L - 1) // L, 1)
        high = min(hi // a, a * L)
        for t in range(low | 1, high + 1, 2):
            if gcd(a, t) != 1:
                continue
            splits += 1
            q, D = a * t, t**4
            x, y = (C, D) if C > D else (D, C)
            n0, n1, m0, m1 = 0, 1, 1, 0
            while y:
                z, h = divmod(x, y)
                if h == 0:
                    break
                n, m = z*n1 + n0, z*m1 + m0
                k = n*m
                if k > K:
                    break
                if h <= H:
                    den = hpow[h] * k**7
                    num = q**8
                    if den < (num << B):
                        u, v = (m, n) if C > D else (n, m)
                        assert abs(C*u - D*v) == h
                        midpoint = C*u + D*v
                        ns = isqrt(k)**2 != k
                        p = isqrt(midpoint)
                        sq = ns and p*p == midpoint
                        valid = sq and gcd(p, k*q) == 1
                        win = valid and q**5 > h**6 * p**3 * k
                        flags = (1, ns, sq, valid, win)
                        for j, flag in enumerate(flags):
                            stats[0][j] += flag
                            if den < num:
                                stats[1][j] += flag
                        if ns and (best is None or num*best[1] > best[0]*den):
                            best = (num, den, q, a, t, u, v, h, k, midpoint, p)
                        if sq:
                            assert p**4 - h*h == k*q**4
                            print("MIDPOINT q,a,t,u,v,h,k,p,valid,win",
                                  q,a,t,u,v,h,k,p,valid,win, flush=True)
                        if win:
                            M, P = k*q**4, h*h*p*k*q
                            assert M*M > P**3
                            print("WITNESS p,q,k,s,d,M,P,Legendre",
                                  p,q,k,4,h*h,M,P,
                                  (2*p*q-1)**4 < 16*k*q**8 < (2*p*q+1)**4,
                                  flush=True)
                x, y = y, h
                n0, n1, m0, m1 = n1, n, m1, m
        if a in (1000, 4000, 16000, 64000):
            print("through a", a, "splits", splits, "counts", stats, flush=True)

    print("COMPLETE even q:", lo, "< q <=", hi, "size-filtered coprime splits", splits)
    print("columns", labels)
    print("W > 2^-120", stats[0], "W > 1", stats[1])
    print("best relaxed nonsquare (Wnum,Wden,q,a,t,u,v,h,k,midpoint,isqrt)", best)

scan()
```
