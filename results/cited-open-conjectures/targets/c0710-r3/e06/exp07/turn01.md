```python
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, isqrt, comb
from shutil import which
from sympy import divisors, factorint

H = 160
OLD = 116_400_000

@lru_cache(None)
def ds(n):
    return tuple(map(int, divisors(n)))

@lru_cache(None)
def unity(q):
    r = 1
    for p, e in factorint(q).items():
        r *= (1 if e == 1 else 2 if e == 2 else 4) if p == 2 else 2
    return r

@lru_cache(maxsize=200000)
def linear(q, d):
    g = gcd(2*d, q)
    if d*d % g:
        return None
    m = q // g
    return ((-d*d//g) * pow(2*d//g, -1, m) % m, m)

def solve(q, offsets):
    R, M = 0, 1
    for d in offsets:
        z = linear(q, d)
        if z is None:
            return None
        b, m = z
        g = gcd(M, m)
        if (b-R) % g:
            return None
        k = (b-R)//g * pow(M//g, -1, m//g) % (m//g)
        R, M = R + M*k, M*(m//g)
        if gcd(R, M) != 1:
            return None
    return R, M

intervals = defaultdict(set)
eligible, realized = set(), set()
seed_count = 0
for D in range(3, H+1):
    bound = (64*D*D + 220)//221
    end = [i*D*(D-i) for i in range(D)]
    for j in range(2, D):
        for i in range(1, j):
            G = gcd(end[i], end[j], i*j*(j-i))
            if G < bound:
                continue
            for q in reversed(ds(G)):
                if q < bound:
                    break
                if q > 1536 and unity(q) < 25:
                    continue
                eligible.add(q)
                z = solve(q, (D, i, j))
                if z is None:
                    continue
                xmax = (221*q-D*D)//(2*D)
                for x in range(z[0], xmax+1, z[1]):
                    if gcd(x, q) != 1:
                        continue
                    assert all(d*(2*x+d) % q == 0 for d in (i,j,D))
                    w = D*(2*x+D)//q
                    t, r = divmod(x*x, q)
                    intervals[q,r].add((t+w-221, t))
                    realized.add(q)
                    seed_count += 1

best = {}
windows = 0
for (q,r), spans in sorted(intervals.items()):
    merged = []
    for lo,hi in sorted(spans):
        if merged and lo <= merged[-1][1]+1:
            merged[-1][1] = max(merged[-1][1], hi)
        else:
            merged.append([lo,hi])
    for lo,hi in merged:
        P = [0]
        for t in range(lo, hi+222):
            v = r+t*q
            P.append(P[-1] + int(v >= 0 and isqrt(v)**2 == v))
        windows += hi-lo+1
        for t in range(lo,hi+1):
            hits = P[t-lo+222]-P[t-lo]
            band = "q<=1536" if q <= 1536 else "q>1536"
            if band not in best or hits > best[band][0]:
                best[band] = (hits, q, r+t*q)
            if hits >= 25:
                a = r+t*q
                print("WIN", q, a, [(k,isqrt(a+k*q)) for k in range(222)
                                    if a+k*q >= 0 and isqrt(a+k*q)**2 == a+k*q])
                raise SystemExit

print("benchmark", sum(isqrt(1+24*k)**2 == 1+24*k for k in range(222)))
print("H, triples, contiguous q bound:", H, comb(H,3), 64*H*H//221)
print("eligible moduli, realized moduli, max realized, realized beyond old:",
      len(eligible), len(realized), max(realized), sum(q > OLD for q in realized))
print("primitive seeds, distinct windows, best (hits,q,a):", seed_count, windows, best)
print("available accelerators:", {p:which(p) for p in ("g++","clang++","cc")})
```
