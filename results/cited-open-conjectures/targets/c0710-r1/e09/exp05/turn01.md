```python
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from sympy import divisors, factorint

N = 77
mask = (1 << N) - 1

def hits(a, q):
    out = []
    for i in range(N):
        v = a + i*q
        if v >= 0:
            x = isqrt(v)
            if x*x == v:
                out.append((i, x))
    return out

@lru_cache(None)
def prime_power(n):
    return n > 1 and len(factorint(n)) == 1

benchmark = hits(1, 24)
print("benchmark (index, root):", benchmark, flush=True)
assert len(benchmark) == 14

for C in (120*7*11*13*17, 120*7*11*13*17*19):
    best, witness = -1, None
    all_P = set()
    print("C =", C, flush=True)
    print("h, splits, discriminants, square_discriminants, placements,"
          " distinct_P, windows_with_multiplicity, max_hits", flush=True)

    for h in range(1, 7):
        M = h*C//4
        # The two half-factors (y-x)/2 and (y+x)/2 are coprime:
        # any common prime would divide x and hCP, and rad(h) divides C.
        # Removing P from its half-factor therefore leaves a unitary split of M.
        parts = [(int(u), M//int(u)) for u in divisors(M)
                 if gcd(int(u), M//int(u)) == 1]
        parts.sort()
        ts = [(t, t*C, (t*C)**2) for t in range(1, N-h)]
        checks = len(parts)*(len(parts)-1)//2 * len(ts)
        squares = placements = windows = 0
        local_best = -1
        local_P = set()

        for (u1, v1), (u2, v2) in combinations(parts, 2):
            # x_i = |u_i P - v_i|. Equal splits cannot give distinct starts.
            # x_2^2 - x_1^2 = A P^2 - B = +/- t C P.
            A, B = u2*u2-u1*u1, v1*v1-v2*v2
            fourAB, den = 4*A*B, 2*A
            for t, tc, tc2 in ts:
                D = tc2 + fourAB
                z = isqrt(D)
                if z*z != D:
                    continue
                squares += 1
                for num in (z+tc, z-tc):
                    P, rem = divmod(num, den)
                    if rem or gcd(P, C) != 1 or not prime_power(P):
                        continue
                    q = C*P
                    x1, x2 = abs(u1*P-v1), abs(u2*P-v2)
                    anchor = min(x1, x2)**2
                    assert gcd(anchor, q) == 1 and abs(x2*x2-x1*x1) == t*q
                    assert all(isqrt(anchor+i*q)**2 == anchor+i*q
                               for i in (0, h, t, t+h))
                    placements += 1
                    local_P.add(P)

                    # All containing windows start at anchor-j*q, 0 <= j <= slack.
                    slack = N-1-t-h
                    first = anchor-slack*q
                    bits = 0
                    for i in range(N+slack):
                        v = first+i*q
                        if v >= 0 and isqrt(v)**2 == v:
                            bits |= 1 << i
                    for k in range(slack+1):
                        count = ((bits >> k) & mask).bit_count()
                        windows += 1
                        local_best = max(local_best, count)
                        if count >= best:
                            a = first+k*q
                            key = (q, abs(a), a)
                            if count > best or key < witness:
                                best, witness = count, key

        all_P.update(local_P)
        print(h, len(parts), checks, squares, placements, len(local_P),
              windows, local_best, flush=True)

    if witness is not None:
        q, _, a = witness
        cert = hits(a, q)
        assert len(cert) == best
        print("best containing window:", dict(C=C, P=q//C, q=q, a=a,
              count=best, index_root_pairs=cert), flush=True)
    print("distinct P with placements:", len(all_P),
          "range:", (min(all_P), max(all_P)) if all_P else None, flush=True)
```
