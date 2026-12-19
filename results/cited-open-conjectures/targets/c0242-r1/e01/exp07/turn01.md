```python
from bisect import bisect_left, bisect_right
from math import comb, isqrt
from time import monotonic

START, STOP = 4096, 32767
P, T = 2147483647, 1 << 48
limit = STOP + 5 * (isqrt(STOP) + 1) + 4096
sieve = bytearray(b"\1") * (limit + 1)
sieve[:2] = b"\0\0"
for p in range(2, isqrt(limit) + 1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit - p*p)//p + 1)
primes = [p for p in range(2, limit + 1) if sieve[p]]
inv = [0, 1]
for i in range(2, limit + 1):
    inv.append(-(P//i) * inv[P % i] % P)

def search(m):
    # B_s = binom(2m,m-s)/C. The recurrence below certifies
    # L[s] <= T*B_s <= L[s]+s, without computing a large binomial.
    S = 5 * (isqrt(m) + 1)
    j = bisect_right(primes, m + S)
    p1, p2 = primes[j:j+2]
    assert 2*(p2-m) < m
    H = p1-m-1
    L, v = [T], [2]
    for s in range(1, H+1):
        L.append(L[-1]*(m-s+1)//(m+s))
        v.append(-v[-1]*(m-s+1)*inv[m+s] % P)
    assert 12*S*S*(L[S]+S) < T and S*(S+1) >= m

    # Thus b<S: otherwise the first coordinate gives B_a>1/4,
    # but the second gives a^2 B_a <= 3 S^2 B_S < 1/4,
    # since s^2 B_s decreases when s(s+1)>=m.
    #
    # For a prime m+b<p<=m+d, p divides C and precisely those
    # binom(2m,m-s) with s<p-m. A lone surviving d is impossible.
    # If c,d survive, their two columns require c+d=p modulo p,
    # hence c+d=p. Thus d>=p2-m is impossible (both primes would
    # have to equal c+d). Now c+d<m, so no prime lies in (m+b,m+d].
    # Therefore b,c,d occupy one prime gap and d<=H.
    x = [(-z if s & 1 else z) for s, z in enumerate(L)]
    order = sorted((x[a], a) for a in range(1, H+1)
                   if 8*(L[a]+a) >= T)
    xs = [z for z, a in order]
    w = [z*s*s % P for s, z in enumerate(v)]
    hits1 = hits2 = 0
    start = 1
    while start <= H:
        end = primes[bisect_right(primes, m+start)]-m-1
        assert end <= H
        keys = set()
        for c in range(start+1, end):
            b = c-1
            if b < S:
                # Any solution has |1/2 - (-1)^a B_a| <= 3 B_b.
                rad = 3*(L[b]+b) + H
                lo = bisect_left(xs, T//2-rad)
                hi = bisect_right(xs, T//2+rad)
                vb = v[b]
                keys.update((v[a]-vb) % P for _, a in order[lo:hi] if a < b)
            if not keys:
                continue
            for d in range(c+1, end+1):
                key = (1-v[c]+v[d]) % P
                if key not in keys:
                    continue
                # Recover all colliding earlier pairs, not just one.
                for b in range(start, min(c, S)):
                    for a in range(1, b):
                        if (v[a]-v[b]) % P != key:
                            continue
                        hits1 += 1
                        if (w[a]-w[b]+w[c]-w[d]) % P:
                            continue
                        hits2 += 1
                        C = comb(2*m, m)
                        z = [(-1)**s * comb(2*m, m-s) for s in (a,b,c,d)]
                        u0 = z[0]-z[1]+z[2]-z[3]
                        u2 = sum(t*s*s for t,s in zip(
                            (z[0],-z[1],z[2],-z[3]), (a,b,c,d)))
                        if (2*u0-C, u2) == (0, 0):
                            return hits1, hits2, (m,a,b,c,d)
        start = end+1
    return hits1, hits2, None

def certificate(hit):
    m, *offsets = hit
    n = 2*m+1
    cuts = sorted([m] + [m+t for s in offsets for t in (-s,s)])
    print("MATCH (m,a,b,c,d) =", hit, "n =", n)
    print("exact vector = (binom(%d,%d)/2, 0); residual = (0,0)" % (2*m,m))
    print("F(k) = number of cuts strictly below k, modulo 2; cuts =", cuts)
    for r in range(n, 0, -1):
        # Newton coefficient Delta^r F(0), by summing each unit step.
        diff = sum((-1)**(r-1-t+i)*comb(r-1,t)
                   for i,t in enumerate(cuts) if t < r)
        if diff:
            print("highest nonzero Newton coefficient at r =", r,
                  "sign =", 1 if diff > 0 else -1, "deficit =", n-r)
            break
        print("Delta^%d F(0) = 0" % r)

t0 = monotonic()
h1 = h2 = 0
for m in range(START, STOP+1):
    i, j, hit = search(m)
    h1 += i
    h2 += j
    if hit:
        certificate(hit)
        break
    if (m+1) % 4096 == 0:
        print("completed through m =", m, "modular hits =", (h1,h2), flush=True)
    if monotonic()-t0 > 235:
        break
print("inclusive m range:", START, m, "modular hits (one coordinate, both):", h1,h2)
if not hit:
    print("exact matches: 0; ordered quadruples ruled out:",
          comb(m+1,5)-comb(START,5))
```
