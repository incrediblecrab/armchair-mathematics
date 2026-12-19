```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import groupby, product
from math import gcd, isqrt, prod
from sympy import divisors, factorint

# Reconstruct a second complete offline catalog, now bounded by radical
# rather than primarily by height. No perfect-power condition is used
# until after all quality > 3/2 rows have been collected.
Ncap, B = 200_000, 10**30
spf = list(range(Ncap + 1))
for p0 in range(2, isqrt(Ncap) + 1):
    if spf[p0] == p0:
        for j in range(p0*p0, Ncap + 1, p0):
            if spf[j] == j:
                spf[j] = p0

@lru_cache(None)
def support(n):
    f = []
    while n > 1:
        p = spf[n]
        n //= p
        if n % p == 0:
            return None
        f.append(p)
    return tuple(f)

@lru_cache(None)
def patterns(m):
    # Each unordered partition into two or three nonempty supports once.
    # In a two-part partition the missing term has radical 1.
    ans = []
    for tail in product(range(3), repeat=m-1):
        labels = (0,) + tail
        if 1 not in labels or (2 in labels and labels.index(2) < labels.index(1)):
            continue
        ans.append(tuple(tuple(i for i in range(m) if labels[i] == h)
                         for h in range(3)))
    return ans

@lru_cache(None)
def values(r):
    # All n <= B of radical exactly r, including n=1 when r=1.
    v = [r]
    for p in support(r):
        extra = []
        for n in v:
            while n <= B//p:
                n *= p
                extra.append(n)
        v.extend(extra)
    return v

@lru_cache(None)
def universal(r):
    # For 1 <= w <= B with r | w, rad(w)=r iff w divides universal(r).
    u = 1
    for p in support(r):
        pe = p
        while pe <= B//p:
            pe *= p
        u *= pe
    return u

partitions = []
for N in range(2, Ncap+1, 4):  # radical must be even and squarefree
    f = support(N)
    if f is None or len(f) < 2:
        continue
    for pat in patterns(len(f)):
        rs = sorted((len(I), -prod(f[i] for i in I)) for I in pat)
        x, y, z = (-entry[1] for entry in rs)
        partitions.append((z,y,x))
partitions.sort()

catalog = {}
def record(v, w, h, N):
    t = tuple(sorted((v,w,h)))
    assert t[0] < t[1] and t[0]+t[1] == t[2] <= B
    assert gcd(t[0],t[1]) == 1 and t not in catalog
    catalog[t] = N

for (z,y), chunk in groupby(partitions, key=lambda row:row[:2]):
    bucket = defaultdict(list)
    for w in values(y):
        bucket[w % z].append(w)
    U = universal(z)
    for _, _, x in chunk:
        N = x*y*z
        N3 = N**3
        for v in values(x):
            # The third term is v+w or |v-w|. Its assigned radical z
            # must divide it, so only two residue buckets can contribute.
            for w in bucket.get((-v) % z, ()):
                h = v+w
                if h <= B and h*h > N3 and U % h == 0:
                    record(v,w,h,N)
            for w in bucket.get(v % z, ()):
                h = abs(v-w)
                if h and max(v,w)**2 > N3 and U % h == 0:
                    record(v,w,h,N)

small = {(1,4374,4375), (343,59049,59392), (2,6436341,6436343),
         (121,48234375,48234496)}
assert {t for t in catalog if t[2] <= 10**9} == small
counts = Counter(catalog_rows=len(catalog))
results = []
print("Source: complete radical-partition reconstruction; N <=",Ncap,
      "and c <=",B,"; unordered support partitions:",len(partitions))
for (a,b,c), N in sorted(catalog.items(), key=lambda item:item[0][2]):
    fs = [{int(p):int(e) for p,e in factorint(h).items()} for h in (a,b,c)]
    assert N == prod(prod(f) for f in fs) and c*c > N**3
    passed = b*b > N**3
    print("Catalog row:", (a,b,c), "N:", N, "passes b filter:", passed)
    if not passed:
        continue
    counts["pass_b_filter"] += 1
    for H,T,hf,tf in ((b,c,fs[1],fs[2]), (c,b,fs[2],fs[1])):
        for s in map(int,divisors(gcd(*hf.values()))):
            if s < 4:
                continue
            counts["power_assignments"] += 1
            p = prod(l**(e//s) for l,e in hf.items())
            q = prod(l**(e//s) for l,e in tf.items())
            k = T//q**s
            assert p**s == H and k*q**s == T and gcd(p,k*q) == 1
            if k == 1:
                counts["rational_rejected"] += 1
                continue
            assert any(e%s for e in tf.values()) and p*q > 1
            P = a*p*k*q
            assert P%N == 0 and (a*b*c)%P == 0
            R = Fraction(b*b,P**3)
            legendre = (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s
            if R > 1:
                assert legendre
                counts["wins"] += 1
            results.append((R,(a,b,c),s,p,q,k,H-T,P,N,legendre))
print("Counts:",dict(counts))
print("R,triple,s,p,q,k,d,P,N,Legendre:")
for row in sorted(results,reverse=True):
    print(row)
assert any(row[0]==Fraction(4782969,10609624) and row[2:8]==(5,23,9,109,2,45126)
           for row in results)
```
