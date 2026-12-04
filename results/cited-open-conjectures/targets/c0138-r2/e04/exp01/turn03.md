```python
from math import gcd, isqrt

Q, K, B = 1 << 22, 1 << 20, 256
ds = tuple(d for D in range(1, 8) for d in (D, -D))

def iroot(n, e):
    lo, hi = 0, 1 << ((n.bit_length() + e - 1) // e)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**e <= n:
            lo = mid
        else:
            hi = mid
    return lo

qmin = {d: 1 + iroot(abs(d)**12 * K**7, 8) for d in ds}
pmax = {d: iroot((2 * Q**9 - 1) // abs(d)**3, 7) for d in ds}
assert (B + 1)**4 > max(pmax.values())

sieve = bytearray(b"\x01") * (Q + 1)
sieve[:2] = b"\x00\x00"
for l in range(2, isqrt(Q) + 1):
    if sieve[l]:
        sieve[l*l::l] = bytes((Q - l*l)//l + 1)

def prime_roots(l):
    if l == 2:
        for d in ds:
            yield d, (1,) if d % 2 else ()
        return

    T = (l - 1) & -(l - 1)
    m = (l - 1) // T
    u = 1 if m % 4 == 3 else 3
    e = (1 + u*m) // 4
    correction = {1: 1}
    unity = (1, -1)
    if T >= 4:
        z = 2
        while pow(z, (l-1)//2, l) != l-1:
            z += 1
        g = pow(z, m, l)  # order T
        i = pow(g, T//4, l)
        unity = (1, -1, i, -i)
        step, adj = pow(g, 4, l), pow(g, -u, l)
        a = b = 1
        for _ in range(1, T//4):
            a, b = a*step % l, b*adj % l
            correction[a] = b

    for d in ds:
        # If d^m = g^(4j), then (d^e g^(-uj))^4 = d.
        # Multiplication by the fourth roots of unity gives every root.
        b = correction.get(pow(d, m, l))
        if b is None:
            rr = ()
        else:
            x = pow(d, e, l) * b % l
            rr = tuple(x*v % l for v in unity)
        if l <= 127:
            assert sorted(rr) == [x for x in range(1, l) if (x**4-d) % l == 0]
        yield d, rr

def bounded_lifts(l, d, rr, limit):
    if l == 2:
        m = 2
        while rr and m <= limit:
            rr = [y for x in rr for y in (x, x+m)
                  if y <= limit and (y**4-d) % (2*m) == 0]
            m *= 2
        yield from rr
    else:
        for x in rr:
            m = l
            inv = pow(4*x**3, -1, l)
            while m <= limit and x <= limit:
                x += m * (((d-x**4)//m * inv) % l)
                m *= l
            if x <= limit:
                yield x

def search():
    primes = powers = local_matches = 0
    bounded, eligible = set(), set()
    for l in range(2, Q + 1):
        if not sieve[l]:
            continue
        hs = []
        h = l
        while h <= Q:
            if h > B:
                hs.append((h, h**4))
            h *= l
        if not hs:
            continue
        primes += 1
        powers += len(hs)
        for d, rr in prime_roots(l):
            for p in bounded_lifts(l, d, rr, pmax[d]):
                # K = 32^4 is excluded; k >= K+1 and q^4 > |d| force p > 32q.
                hi = min(Q, (p-1)//32)
                if hi < qmin[d]:
                    continue
                W = p**4 - d
                bound = abs(d)**3 * p**7
                for h, h4 in hs:
                    if h > hi or W % h4:
                        break
                    local_matches += 1
                    # h^4 > pmax[d]: the single local congruence already
                    # fixes p. Exact division imposes all remaining CRT factors.
                    start = ((qmin[d] + h-1)//h)*h
                    for q in range(start, hi+1, h):
                        if (q//h) % l == 0 or bound >= 2*q**9:
                            continue
                        k, rem = divmod(W, q**4)
                        if rem:
                            continue
                        item = (k, p, q, d)
                        bounded.add(item)
                        if (k < K or gcd(p, q) != 1 or gcd(p, k) != 1
                                or isqrt(isqrt(k))**4 == k):
                            continue
                        eligible.add(item)
                        M, c = sorted((W, p**4))
                        P = abs(d)*p*k*q
                        if M*M > P**3:
                            assert (2*p*q-1)**4 < k*(2*q*q)**4 < (2*p*q+1)**4
                            print("WITNESS (s,k,p,q,d,M,c,P,M^2,P^3):",
                                  (4, k, p, q, d, M, c, P, M*M, P**3))
                            return
    print("Completed k >= 2^20, 2 <= q <= 2^22 with a maximal prime power > 256.")
    print("Primes, prime powers, bounded local matches:", primes, powers, local_matches)
    print("Distinct full bounded solutions, eligible, hits:", len(bounded), len(eligible), 0)
    print("First eligible (k,p,q,d):", sorted(eligible)[:10])

search()
```
