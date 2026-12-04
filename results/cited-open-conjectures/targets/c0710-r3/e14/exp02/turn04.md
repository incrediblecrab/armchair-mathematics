```python
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt

S = (2, 3, 5, 7, 11, 13, 17)
H = 27295744
values = [(1, 0)]
for j, p in enumerate(S):
    more = []
    for n, mask in values:
        n *= p
        while n <= H:
            more.append((n, mask | (1 << j)))
            n *= p
    values.extend(more)
masks = dict(values)
allowed = [sorted(n for n, m in values if not m & k) for k in range(128)]
triples = []
for z, k in values:
    row = allowed[k]
    for h in range(bisect_right(row, z // 2)):
        a = row[h]
        if z-a in masks:
            triples.append((a, z-a, z))
triples.sort()
assert sha256("".join(f"{a},{b},{z}\n" for a,b,z in triples).encode()).hexdigest() == \
    "152455be90e267db98bcb7a95ea44506aeaa90db5bc01b92d5a6b953995bb227"
ratios = {(x,z) for a,b,z in triples for x in (a,b)}

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def smooth(n):
    for p in S:
        while n % p == 0:
            n //= p
    return n == 1

def seed(i,j,u,v):
    E, F = j*u-i*v, i*v*v-j*u*u
    if E <= 0 or F <= 0:
        return None
    h, k = 4*E*u*v*(v-u), F*F
    g = gcd(h,k)
    q, d = h//g, k//g
    if not square(d) or not smooth(q):
        return None
    assert gcd(q,d) == 1 and square(d+i*q) and square(d+j*q)
    return q,d

# Check every seed, including below the historical cutoffs, so the final
# exclusion need not rely on any earlier contiguous-height search.
for N,J,cutoff,expected in [(57,9,10**17,3753),(222,18,10**14,13903)]:
    seeds = {}
    for j in range(2,J+1):
        for i in range(1,j):
            for u,v in ratios:
                cd = seed(i,j,u,v)
                if cd is not None:
                    seeds.setdefault(cd,j)
    assert len(seeds) == expected
    benchmark = tuple(k for k in range(N) if square(1+24*k))
    hist, tail, ties = Counter(), Counter(), set()
    other_best, other = 0, None
    for (q,d),j in sorted(seeds.items()):
        T = N-1-j
        hit = {k for k in range(-T,N) if square(d+k*q)}
        count = sum(k >= 0 for k in hit)
        for t in range(T+1):
            if t:
                count += int(-t in hit)-int(N-t in hit)
            hist[count] += 1
            if q > cutoff:
                tail[count] += 1
            if count >= len(benchmark):
                ties.add((count,q,d-t*q))
            if q != 24 and count > other_best:
                other_best = count
                other = (q,d-t*q,tuple(k+t for k in sorted(hit) if -t <= k < N-t))
    assert sum(hist.values()) == sum(N-j for j in seeds.values())
    assert (len(benchmark),24,1) in ties
    print("N =",N,"benchmark =",benchmark,"seeds =",len(seeds),
          "distinct differences =",len({q for q,d in seeds}),
          "placements =",sum(hist.values()),"full histogram =",sorted(hist.items()),
          "tail histogram =",sorted(tail.items()),flush=True)
    print("distinct (count,q,a) attaining or exceeding benchmark:",len(ties),
          "distinct q:",sorted({q for _,q,_ in ties}),
          "first and last:",min(ties),max(ties))
    print("largest observed count with q != 24:",other_best,"(q,a,indices):",other,flush=True)
```
