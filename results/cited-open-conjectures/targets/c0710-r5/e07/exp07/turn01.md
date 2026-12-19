```python
from math import gcd, isqrt
from collections import Counter

V = 100_000
spf = list(range(V + 1))
for p in range(2, isqrt(V) + 1):
    if spf[p] == p:
        for n in range(p*p, V + 1, p):
            if spf[n] == n:
                spf[n] = p

def centers(K, factors, p, r):
    exps = factors.copy()
    for prime in (p, r):
        exps[prime] = exps.get(prime, 0) + 1
    ds = [1]
    for prime, exponent in exps.items():
        old = ds[:]
        power = 1
        for _ in range(exponent):
            power *= prime
            ds.extend(d * power for d in old)
    out = set()
    for e in ds:
        if e*e <= K:
            f = K // e
            if (e-f) % 2 == 0:
                out.add((e+f)//2)
    return out

def square(n):
    return n >= 0 and isqrt(n)**2 == n

stages = Counter()
by_band = [Counter() for _ in range(5)]
near = {}
seeds = {}
for v in range(1, V + 1):
    n = v
    factors = {}
    while n > 1:
        p = spf[n]
        factors[p] = factors.get(p, 0) + 2
        n //= p
    L = centers(77*v*v, factors, 7, 11)
    us = [c+9*v for c in L if c > 12*v and c+18*v in L and gcd(c, v) == 1]
    if not us:
        continue
    M = centers(437*v*v, factors, 19, 23)
    for u in us:
        lo, hi = u-21*v in M, u+21*v in M
        label = (lo, hi)
        stages[label] += 1
        by_band[sum(v > t for t in (10, 100, 1000, 10000))][label] += 1
        if lo or hi:
            near.setdefault(label, (u, v))
        if lo and hi:
            q = 2*u*v
            a = u*u + 4*v*v - 26*q
            assert all(square(a+i*q) for i in (5, 47, 17, 35, 24, 28))
            g = gcd(a, q)
            assert square(g)
            seeds.setdefault((a//g, q//g), (u, v, a, q))

print("Primitive candidates passing both h=9 tests, grouped by (lower h=21, upper h=21):", dict(stages))
print("Same groups in v bands ending at 10,100,1000,10000,100000:", list(map(dict, by_band)))
print("First (u,v) passing each nonempty additional test:", near)
print("Distinct six-hit ratios:", len(seeds), "with denominator > 1000000:",
      sum(den > 1_000_000 for num, den in seeds))

benchmark = [(i, isqrt(1+24*i)) for i in range(57) if square(1+24*i)]
print("Benchmark (index,root):", benchmark)
hist = Counter()
best = largest = None
for (num, den), (u, v, a, q) in seeds.items():
    hits = [(i, isqrt(a+i*q)) for i in range(-9, 62) if square(a+i*q)]
    if largest is None or den > largest[0]:
        largest = (den, num, u, v, [(i, x) for i, x in hits if i in (5, 47, 17, 35, 24, 28)])
    for s in range(-9, 6):
        cert = [(i-s, x) for i, x in hits if s <= i <= s+56]
        hist[len(cert)] += 1
        if best is None or len(cert) > best[0]:
            best = (len(cert), u, v, s, a+s*q, q, cert)
print("Largest-denominator seed (den,num,u,v,six index/root pairs):", largest)
print("57-term window histogram:", sorted(hist.items()))
print("Best (count,u,v,s,start,q,window index/root pairs):", best)
print("Winning windows:", sum(n for k, n in hist.items() if k > len(benchmark)))
```
