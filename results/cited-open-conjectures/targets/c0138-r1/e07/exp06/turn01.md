```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic
from sympy import integer_nthroot

def scan_split(lo=2, hi=10**6, seconds=240):
    start = monotonic()
    sieve = bytearray(b"\x01") * (hi + 1)
    sieve[:2] = b"\x00\x00"
    for a in range(2, isqrt(hi) + 1):
        if sieve[a]:
            sieve[a*a::a] = bytes((hi - a*a)//a + 1)

    bins = (3000, 100000, 300000, 1000000)
    # Counts: primes with an eligible r, (r,t,zeta), positive integral
    # reconstructions, primitive ones, primitive with p<q^2 and |w|<q,
    # primitive R>1, surd-convergent R>1.
    counts = {u: [0]*7 for u in bins}
    best = {u: [None, None] for u in bins}  # primitive; primitive surd-convergent
    cutoff = {u: None for u in bins}
    r5s = [r**5 for r in range(65)]
    next_t = hi + 1

    for t in range(11 + 10*max(0, (lo-11+9)//10), hi+1, 10):
        if not sieve[t]:
            continue
        if monotonic() - start > seconds:
            next_t = t
            break
        rs = [r for r in range(3000//t+1, 65) if r % t]
        if not rs:
            continue
        u = next(u for u in bins if t <= u)
        C, H = counts[u], best[u]
        C[0] += 1
        C[1] += 4*len(rs)
        D = t**5
        a = 2
        while (z0 := pow(a, (t-1)//5, t)) == 1:
            a += 1
        z1 = pow(z0, t**4, D)
        roots = [pow(z1, i, D) for i in range(1, 5)]
        assert len(set(roots)) == 4 and z1 % t != 1 and pow(z1, 5, D) == 1
        for z in roots:
            inv = pow(z-1, -1, D)
            for r in rs:
                q = r*t
                q2, qb = q*q, 12*q.bit_length()
                r5 = r5s[r]
                B = inv*r5 % D
                oldh, h, oldA, A, sign = D, B, 0, 1, 1
                while h:
                    # Euclidean remainders give BA-jD = sign*h.
                    # gcd(A,w)=gcd(A,D) because j/A is reduced.
                    if 2*A*h < D and A % t:
                        w = sign*h
                        p = A*r5+w
                        if p > 0:
                            # r^5 | p-w and p=z*w mod t^5, so k is integral.
                            # k>0 and cannot be a fifth power (including 1)
                            # by Fermat's last theorem, since p,q,w are nonzero.
                            C[2] += 1
                            if gcd(h, r) == 1:
                                # t does not divide w; gcd(p,w)=gcd(p,q)=1.
                                C[3] += 1
                                if p < q2 and h < q:
                                    C[4] += 1
                                # Both signs have R <= q^12/(h^15*p^7):
                                # for w>0 use p^5-w^5 >= p^4; for w<0
                                # use k*q^5 > p^5. Prune only by integer bits.
                                e = qb - 15*(h.bit_length()-1) - 7*(p.bit_length()-1)
                                if cutoff[u] is None or e > cutoff[u]:
                                    T = p**5-w**5
                                    k, rem = divmod(T, r5*D)
                                    assert rem == 0 and k >= 2 and gcd(p, k*q) == 1
                                    if sign > 0:
                                        R = Fraction(q**7, h**15*p**3*k)
                                    else:
                                        R = Fraction(p**7, h**15*k**3*q**3)
                                    wins = R > 1
                                    C[5] += wins
                                    if wins or H[1] is None or R > H[1][0]:
                                        # Exact boundary of the CF cylinder on
                                        # the side of p/q containing k^(1/5).
                                        b = (sign*pow(p, -1, q)) % q
                                        v = q+b
                                        conv = sign*(T*v**5-(p*v-sign)**5) > 0
                                        C[6] += wins and conv
                                        j, rem = divmod(B*A-w, D)
                                        assert rem == 0
                                        rec = (R, (r,t,z,j,A,w,p,q,k), conv)
                                        if H[0] is None or R > H[0][0]:
                                            H[0] = rec
                                        if conv and (H[1] is None or R > H[1][0]):
                                            H[1] = rec
                                            # 2^cutoff <= min(R,1).
                                            cutoff[u] = min(0, R.numerator.bit_length()
                                                               - R.denominator.bit_length()-1)
                    quot, rem = divmod(oldh, h)
                    oldh, h = h, rem
                    oldA, A = A, oldA + quot*A
                    sign = -sign

    print("completed inclusive interval:", lo, next_t-1, "next_t:", next_t)
    print("columns: primes, root_cases, integral, primitive, size_filtered, R_wins, convergent_wins")
    for u in bins:
        if not counts[u][0]:
            continue
        print("t bin ending", u, "counts", counts[u])
        for label, item in zip(("primitive best", "convergent best"), best[u]):
            if item is not None:
                R, data, conv = item
                r,t,z,j,A,w,p,q,k = data
                M, P = min(p**5, k*q**5), abs(w)**5*p*k*q
                assert R == Fraction(M*M, P**3) and not integer_nthroot(k, 5)[1]
                print(label, "(r,t,z,j,A,w,p,q,k) =", data,
                      "convergent =", conv, "M =", M, "P =", P, "R =", str(R))
    print("seconds:", round(monotonic()-start, 2))

scan_split()
```
