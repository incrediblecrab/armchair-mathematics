```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt

def square(n):
    return n >= 0 and isqrt(n)**2 == n

# Rebuild positive five-hit sources in 19 terms, starting at their first
# hit x^2, for every primitive step v <= 4096. A second hit gives
# (y-x)(y+x)=v*j, so there is no cutoff on the initial root x.
@lru_cache(None)
def first_roots(n):
    out = []
    for e in range(1, isqrt(n)+1):
        if n % e == 0:
            f = n//e
            if f > e and (f-e) % 2 == 0:
                out.append((f-e)//2)
    return out

sources = {}
for v in range(1, 4097):
    blocks = defaultdict(list)
    for j in range(1, 19):
        for x in first_roots(v*j):
            if gcd(x, v) == 1:
                blocks[x].append(j)
    for x, js in blocks.items():
        if len(js) >= 4:
            sources[x, v, 19] = (0, *js)
print("primitive 19-term sources by hit count:",
      sorted(Counter(map(len, sources.values())).items()))

bench = tuple(j for j in range(57) if square(1+24*j))
sources[1, 24, 57] = bench
print("benchmark:", bench)

# Use the actual source square values T. The required affine map is
# z=k*T-W, where z=r+s and k=h/v. Index triples by their affine shape,
# keeping both orientations and deduplicating identical value triples.
shapes = defaultdict(dict)
for src, js in sources.items():
    x, v, length = src
    for ns in combinations(js, 3):
        for ordered in (ns, ns[::-1]):
            t1, t2, t3 = (x*x+v*n for n in ordered)
            g = gcd(t2-t1, t3-t1)
            shape = (abs(t2-t1)//g, abs(t3-t1)//g)
            shapes[shape].setdefault((t1, t3-t1), (src, ordered))
print("distinct oriented source value triples:", sum(map(len, shapes.values())))

by_product = defaultdict(list)
for r in range(-56, 57):
    for s in range(r+1, 57):
        if r*s and max(0, s)-min(0, r) <= 56:
            by_product[r*s].append((r+s, r, s))

stats = Counter()
lifted = set()
seen = set()
hist = Counter()
best = None
best_rank = None
for K, pairs in by_product.items():
    for triple in combinations(sorted(pairs), 3):
        (z1, r1, s1), (z2, r2, s2), (z3, r3, s3) = triple
        ends = (r1, s1, r2, s2, r3, s3)
        lo, hi = max(0, -min(ends)), min(56, 56-max(ends))
        if lo > hi:
            continue
        stats["offset triples"] += 1
        stats["centered triples"] += hi-lo+1
        g = gcd(z2-z1, z3-z1)
        shape = ((z2-z1)//g, (z3-z1)//g)
        for (t1, dt), witness in shapes.get(shape, {}).items():
            stats["triple matches before choosing center"] += 1
            g = gcd(z3-z1, dt)
            kn, kd = (z3-z1)//g, dt//g
            if kd < 0:
                kn, kd = -kn, -kd
            wn = kn*t1-kd*z1                 # W=wn/kd
            disc = wn*wn-4*K*kd*kd
            if not square(disc):
                continue
            stats["rational discriminant matches"] += 1
            root = isqrt(disc)
            for num in {wn-root, wn+root}:    # tau=num/(2*kd)
                if not square(2*num*kn):     # tau*k=(2*num*kn)/(2*kd)^2
                    continue
                stats["square-scale roots"] += 1
                g = gcd(num, 2*kd)
                p, B = num//g, 2*kd//g
                assert (p*p+K*B*B)*kd == wn*p*B
                for c in range(lo, hi+1):
                    lifted.add((c, K, p, B))
                    A = p-B*c
                    for e in ends:
                        C = p+B*e
                        if C <= 0 or (A, B, C) in seen:
                            continue
                        seen.add((A, B, C))
                        a, q = A*C, B*C
                        hits = tuple(j for j in range(57) if square(a+q*j))
                        hist[len(hits)] += 1
                        rank = (len(hits), -q, -abs(a))
                        if best_rank is None or rank > best_rank:
                            best_rank = rank
                            best = dict(N=57, q=q, a=a, hits=hits,
                                        roots=tuple(isqrt(a+q*j) for j in hits),
                                        center=c, K=K, pairs=triple,
                                        source_and_indices=witness,
                                        tau=(p, B), anchor=c+e)

print("sieve:", dict(stats))
print("distinct (center,K,tau) lifts:", len(lifted))
print("distinct anchored progressions:", len(seen))
print("actual 57-term hit histogram:", sorted(hist.items()))
print("best exact witness:", best)
```
