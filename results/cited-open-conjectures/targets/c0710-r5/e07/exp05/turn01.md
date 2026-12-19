```python
from math import gcd, isqrt
from functools import lru_cache
from collections import Counter, defaultdict

R, W, CUTOFF = 4096, 56, 1_000_000

def square(n):
    return n >= 0 and isqrt(n)**2 == n

benchmark = [(j, isqrt(1 + 24*j)) for j in range(W + 1) if square(1 + 24*j)]
assert len(benchmark) == 12 and square(1 + 24*57)
print("benchmark (index,root):", benchmark)

# Multiplying g,d by k multiplies H by k and leaves z unchanged.
families = defaultdict(list)
for g in range(1, 28):
    for d in range(g + 1, W - g + 1):
        k = gcd(g, d)
        families[g//k, d//k].append(k)
assert sum(map(len, families.values())) == 756

def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % j for j in range(2, isqrt(p) + 1))]

# Bit s in base[r] means 0 < s < r and gcd(r,s) = 1.
base = [max(0, (1 << r) - 2) for r in range(R + 1)]
for p in primes(R):
    mask = ~sum(1 << s for s in range(p, R + 1, p))
    for r in range(p, R + 1, p):
        base[r] &= mask

P = [p for p in primes(97) if p >= 5]
qr = {p: {j*j % p for j in range(p)} for p in P}
repeat = {p: ((1 << (p * (R//p + 1))) - 1) // ((1 << p) - 1) for p in P}
full = (1 << (R + 1)) - 1

@lru_cache(None)
def sieve_table(p, c):
    # For p not dividing g*r, divide H² by g²*r⁴ and write t=s/r.
    good = [t for t in range(p) if ((1-t*t)**2 + 4*c*t*t) % p in qr[p]]
    if len(good) == p:
        return None
    rows = [full]  # p | r: the original expression is automatically a square mod p.
    for a in range(1, p):
        period = sum(1 << ((a*t) % p) for t in good)
        rows.append(period * repeat[p])
    return len(good), rows

filters = {}
for g, d in families:
    tabs = []
    for p in P:
        if g % p:
            tab = sieve_table(p, pow(d * pow(g, -1, p), 2, p))
            if tab is not None:
                n, rows = tab
                tabs.append(((p + (p-1)*n) / (p*p), p, rows))
    filters[g, d] = [(p, rows) for _, p, rows in sorted(tabs)]

def ratio_parts(r, s, g, d, h):
    # z=T/L, u=U/L. For scale k the exact ratio delta/u² is num/(k*den).
    T, L = 2*d*r*s + h, g*(r*r-s*s)
    U = s*T - r*L
    return 4*r*s*T*L, g*U*U

def reduce_ratio(num, den):
    v = gcd(num, den)
    return num//v, den//v

num, den = ratio_parts(5, 1, 4, 11, 146)
assert reduce_ratio(num, den) == (120, 49)
assert [isqrt(49 + 120*j) for j in (0, 4, 11, 15)] == [7, 23, 37, 43]

seeds = {}  # (anchored first square B, step q, g, d) -> generating (r,s)
counts = Counter()

def report(bound):
    hist, placements = Counter(), Counter()
    best_n, best_key, witness = -1, None, None
    for (B, q, g, d), (r, s) in seeds.items():
        lo = g + d - W
        hits = {j: isqrt(B + q*j) for j in range(lo, W + 1) if square(B + q*j)}
        assert all(j in hits for j in (0, g, d, g+d))
        n = sum(lo <= j <= lo + W for j in hits)
        seed_best = n
        for start in range(lo, 1):
            if start != lo:
                n += int(start + W in hits) - int(start - 1 in hits)
            placements[n] += 1
            seed_best = max(seed_best, n)
            key = (q, B + q*start, B, g, d)
            if n > best_n or (n == best_n and key < best_key):
                best_n, best_key = n, key
                cert = [(j-start, x) for j, x in hits.items() if start <= j <= start+W]
                assert len(cert) == n
                witness = dict(N=57, a=B + q*start, q=q, B=B, g=g, d=d,
                               r=r, s=s, start=start, index_root=cert)
        hist[seed_best] += 1
    print("r <=", bound, "shapes", 756, "primitive shapes", len(families),
          "coprime ratios per shape", sum(m.bit_count() for m in base[:bound+1]))
    print("cumulative enumeration:", dict(counts))
    print("distinct retained (B,q,g,d):", len(seeds),
          "distinct (B,q):", len({(B,q) for B,q,g,d in seeds}),
          "distinct q:", len({q for B,q,g,d in seeds}))
    print("best hits per seed histogram:", sorted(hist.items()))
    print("hits per seed-window placement histogram:", sorted(placements.items()))
    print("best exact witness:", witness, flush=True)

for lower, upper in [(2, 1024), (1025, R)]:
    for (g, d), scales in families.items():
        tabs = filters[g, d]
        for r in range(lower, upper + 1):
            mask = base[r]
            for p, rows in tabs:
                mask &= rows[r % p]
                if not mask:
                    break
            while mask:
                bit = mask & -mask
                mask ^= bit
                s = bit.bit_length() - 1
                counts["primitive isqrt tests"] += 1
                rad = (2*d*r*s)**2 + (g*(r*r-s*s))**2
                h = isqrt(rad)
                if h*h != rad:
                    continue
                counts["square H by full shape"] += len(scales)
                num, den = ratio_parts(r, s, g, d, h)
                if not den:
                    counts["u=0 by full shape"] += len(scales)
                    continue
                for k in scales:
                    q, B = reduce_ratio(num, k*den)
                    if square(B):
                        counts["square B by full shape"] += 1
                        if q > CUTOFF:
                            counts["retained before deduplication"] += 1
                            seeds.setdefault((B, q, k*g, k*d), (r, s))
    report(upper)
```
