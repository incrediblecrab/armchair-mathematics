```python
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod
import numpy as np
from sympy import divisors, factorint, integer_nthroot, primerange

# Reconstruct an offline catalog slice: ALL coprime a<b, a+b=c<=B with
# c^2 > rad(abc)^3. No power or surd assumption is used to generate the rows.
B = 10**9
block = 10**7
Nmax = int(integer_nthroot(B*B-1, 3)[0])
assert Nmax**3 < B*B <= (Nmax+1)**3

# Order the three terms by radical r1<r2<r3 (distinct by coprimality).
# Then r1^3 <= Nmax and r2 <= isqrt(Nmax//r1). Generate every possible
# first and second term from its exact prime support.
by_rad = {}
for r in range(1, isqrt(Nmax)+1):
    f = factorint(r)
    if any(e != 1 for e in f.values()):
        continue
    values = [r]
    for ell in map(int, f):
        more = []
        for v in values:
            while v <= B//ell:
                v *= ell
                more.append(v)
        values.extend(more)
    by_rad[r] = values

groups = []
for r, xs in by_rad.items():
    if r**3 > Nmax:
        continue
    limit = isqrt(Nmax//r)
    pairs = sorted((y,t) for t,ys in by_rad.items() if r<t<=limit and gcd(r,t)==1
                   for y in ys)
    if pairs:
        ys, ts = zip(*pairs)
        groups.append((r, xs, ys, np.array(ys, dtype=np.int64),
                       np.array(ts, dtype=np.int64)))

# Compute rad(z) exactly in blocks: start at z and divide out one ell
# for each ell^j | z, j>=2. The remaining term z must be x+y or |x-y|.
powers = []
for ell in primerange(2, isqrt(B)+1):
    u = ell*ell
    while u <= B:
        powers.append((u, np.uint32(ell)))
        u *= ell
powers.sort()

catalog = {}
for lo in range(1, B+1, block):
    hi = min(B, lo+block-1)
    rz = np.arange(lo, hi+1, dtype=np.uint32)
    for u, ell in powers:
        if u > hi:
            break
        start = (-lo) % u
        if start <= hi-lo:
            rz[start::u] //= ell
    for r, xs, ykeys, yall, tall in groups:
        for x in xs:
            for op, lower, upper in ((0,lo-x,hi-x), (1,x+lo,x+hi), (2,x-hi,x-lo)):
                i, j = bisect_left(ykeys,lower), bisect_right(ykeys,upper)
                if i == j:
                    continue
                y, t = yall[i:j], tall[i:j]
                z = x+y if op==0 else (y-x if op==1 else x-y)
                w = rz[z-lo]
                N = (r*t)*w
                ix = np.flatnonzero((w>t) & (N<=Nmax))
                if not ix.size:
                    continue
                c = z[ix] if op==0 else np.maximum(x,y[ix])
                # Both powers fit signed int64 after the Nmax filter.
                ix = ix[c*c > N[ix]**3]
                for h in ix:
                    triple = tuple(sorted((x, int(y[h]), int(z[h]))))
                    a,b,c0 = triple
                    n = int(N[h])
                    assert a<b and a+b==c0 and gcd(a,b)==1 and c0*c0>n**3
                    assert triple not in catalog
                    catalog[triple] = n

# Independent exhaustiveness check at a small cutoff.
D = 500
rad = [0]+[prod(map(int,factorint(x))) for x in range(1,D+1)]
assert {t for t in catalog if t[2]<=D} == {
    (a,c-a,c) for c in range(3,D+1) for a in range(1,(c+1)//2)
    if gcd(a,c)==1 and c*c>(rad[a]*rad[c-a]*rad[c])**3}

counts = Counter(catalog_rows=len(catalog))
eligible = []
results = []
for (a,b,c), N in sorted(catalog.items(), key=lambda item:item[0][2]):
    fs = [{int(l):int(e) for l,e in factorint(x).items()} for x in (a,b,c)]
    assert N == prod(prod(f) for f in fs)
    if b*b <= N**3:
        continue
    eligible.append((a,b,c))
    counts["pass_b_filter"] += 1
    for H,T,hf,tf in ((b,c,fs[1],fs[2]), (c,b,fs[2],fs[1])):
        for s in map(int,divisors(gcd(*hf.values()))):
            if s<4:
                continue
            counts["power_assignments"] += 1
            p = prod(l**(e//s) for l,e in hf.items())
            q = prod(l**(e//s) for l,e in tf.items())
            k = T//q**s
            assert p**s==H and k*q**s==T and gcd(p,k*q)==1
            if k==1:
                counts["rational_rejected"] += 1
                continue
            P = a*p*k*q
            assert p*q>1 and any(e%s for e in tf.values()) and P%N==0 and a*b*c%P==0
            R = Fraction(b*b,P**3)
            legendre = (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s
            results.append((R,(a,b,c),s,p,q,k,H-T,P,N,legendre))
            if R>1:
                assert legendre
                counts["wins"] += 1

print("Source: independently reconstructed complete c^2>N^3 catalog, c <=", B)
print("Counts:",dict(counts))
print("Rows passing b^2>N^3 (a,b,c):",eligible)
print("R, triple, s,p,q,k,d,P,N, Legendre:")
for row in sorted(results,reverse=True):
    print(row)
assert any(row[0]==Fraction(4782969,10609624) and row[2:8]==(5,23,9,109,2,45126)
           for row in results)
```
