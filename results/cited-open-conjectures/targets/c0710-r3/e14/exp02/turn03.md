```python
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt

S = (2, 3, 5, 7, 11, 13, 17)
H = 27295744  # Largest denominator found in the certified block-cap enumeration.

# Independently reconstruct the list by denominator instead of largest block.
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
assert len(triples) == len(set(triples)) == 1433
assert max(z for a, b, z in triples) == H
ratios = sorted({(x,z) for a,b,z in triples for x in (a,b)})
assert len(ratios) == 2865
data = "".join(f"{a},{b},{z}\n" for a,b,z in triples).encode("ascii")
print("triples SHA256, ASCII a,b,z newline sorted numerically:", sha256(data).hexdigest())

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def factors(n):
    out = []
    for p in S:
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        if e:
            out.append((p,e))
    return n, out

# Use the actual rational roots, then derive the reduced difference.
# Relative to the first root, the last root is 1+2Ev/F.
def seed(i,j,u,v):
    E, F = j*u-i*v, i*v*v-j*u*u
    if E <= 0 or F <= 0:
        return None
    num, den = (F+2*E*v)**2-F**2, j*F**2
    g = gcd(num,den)
    c,d = num//g, den//g
    if not square(d) or factors(c)[0] != 1:
        return None
    assert square(d+i*c) and square(d+j*c)
    return c,d

assert seed(1,3,5,9) == (120,1)
for N,J,cutoff,expected in [(57,9,10**17,3753),(222,18,10**14,13903)]:
    seeds = {}
    for j in range(2,J+1):
        for i in range(1,j):
            for u,v in ratios:
                cd = seed(i,j,u,v)
                if cd is not None:
                    seeds.setdefault(cd,(i,j,u,v))
    assert len(seeds) == expected
    benchmark = [k for k in range(N) if square(1+24*k)]
    print("N",N,"benchmark",len(benchmark),"distinct seeds",len(seeds))
    histogram = Counter()
    for (q,d),(i,j,u,v) in sorted(seeds.items()):
        if q <= cutoff:
            continue
        T = N-1-j
        # The union of every permissible placement is [-T,N-1].
        hits = [k for k in range(-T,N) if square(d+k*q)]
        for t in range(T+1):
            histogram[sum(-t <= k < N-t for k in hits)] += 1
        print("q,d =",q,d,"(i,j,u,v) =",(i,j,u,v),"t = 0..",T,
              "union of hit offsets =",hits,
              "roots =",[isqrt(d+k*q) for k in hits])
    print("all tail placements by exact square count:",sorted(histogram.items()))
```
