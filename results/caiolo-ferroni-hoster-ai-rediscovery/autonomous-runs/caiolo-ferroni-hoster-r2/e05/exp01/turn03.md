```python
from functools import cache, reduce
from itertools import product
from math import comb, prod
from operator import xor
from collections import Counter
import sympy as sp

x, t = sp.symbols("x t")

@cache
def gb(s, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(s, n-1, k-1) + s**k * gb(s, n-1, k)

def step(n, terms, final=False):
    a = [0]*(n//2+1)
    for e, mult, f in terms:
        h = e-int(final)
        for j in range(h//2+1):
            z = mult*(-1)**(e+1+j)*comb(h-j, j)
            for k, c in enumerate(f):
                a[j+k] += z*c
    return a

@cache
def family(s, d):
    D = d-1
    pg = [[1]]
    for j in range(1, d+1):
        pg.append(step(j, [(j-i, gb(s,j,i), pg[i]) for i in range(j)]))
    ie = [s**D] + [0]*D
    for j in range(1, D+1):
        B = (-1)**(j+1)*comb(D,j)*(s-1)**j*s**(D-j)
        ie[j-1] += s*B
        ie[j] -= B
    G, aff, V, C = [], [], [], []
    for j in range(d+1):
        a = [(gb(s,d,j)+(s**d-1)*gb(s,D,j))*z for z in pg[j]]
        if j:
            h = j-1
            meet = sum(ie[i]*gb(s,D-i,h-i) for i in range(h+1))
            p = step(j, [(j-i, meet*gb(s,h,i), pg[i]) for i in range(j)]
                        + [(h-i, gb(s,D-i,h-i), aff[i]) for i in range(h)])
            aff.append(p)
            a = [y+z for y,z in zip(a,p)]
        den = s**(d-j)
        assert all(z % den == 0 for z in a)
        G.append([z//den for z in a])
        terms = [(j+1, 1, [1])]+[(j-h, gb(s,j,h), V[h]) for h in range(j)]
        V.append(step(j+1, terms))
        C.append(step(j, terms, True))
    rows = []
    for i in range(d+1):
        a = [0]*(d//2+1)
        for j, b in enumerate(G[i]):
            for k, c in enumerate(C[d-i]):
                a[j+k] += b*c
        rows.append(a)
    return rows

def at(rows, u):
    return [sum(c*u**i for i,c in enumerate(col)) for col in zip(*rows)]

def unGamma(a, d):
    return sp.Poly.from_list(
        [sum(z*comb(d-2*j,k-j) for j,z in enumerate(a) if j <= k <= d-j)
         for k in range(d,-1,-1)], x, domain=sp.ZZ)

# Independent finite check: enumerate literal column flats, with no graph types
# or trace multiplicities, and use the flag h-vector in Theorem 4.9.
def direct_binary(q, d):
    mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    trace = (0,1) if q == 2 else (0,0,1,1)
    pts = [(0,)*d+(1,)]
    for v in product(range(2),repeat=d):
        if not any(v):
            continue
        heights = {0, v[0]} if sum(v) <= 2 else {0}
        pts.extend(v+(z,) for z in range(q) if trace[z] in heights)
    full = (1<<len(pts))-1
    masks = set()
    for i in range(d+1):
        for tail in product(range(q),repeat=d-i):
            b = (0,)*i+(1,)+tail
            masks.add(sum(1<<k for k,p in enumerate(pts)
                          if reduce(xor,(mul[a][c] for a,c in zip(p,b))) == 0))
    flats = {full}
    for h in masks:
        flats.update([f & h for f in flats])
    flats = sorted(flats,key=int.bit_count)
    N = len(flats)
    outside = [sum(1<<j for j,W in enumerate(flats) if not (W>>k)&1)
               for k in range(len(pts))]
    # Each partial flag count is bounded by the number of ambient complete flags.
    bits = prod((q**i-1)//(q-1) for i in range(1,d+2)).bit_length()
    digit = (1<<bits)-1
    ranks, weighted = [0], [0]
    for j,W in enumerate(flats[1:],1):
        lower = (1<<j)-2
        miss = full ^ W
        while miss and lower:
            b = miss & -miss
            lower &= outside[b.bit_length()-1]
            miss ^= b
        packed, height = 1, 1
        while lower:
            b = lower & -lower
            i = b.bit_length()-1
            height = max(height,ranks[i]+1)
            packed += weighted[i]
            lower ^= b
        ranks.append(height)
        weighted.append(packed << (bits*(1<<(height-1))))
    assert ranks[-1] == d+1
    flag = [(packed>>(bits*i)) & digit for i in range(1<<d)]
    g = [0]*(d//2+1)
    for S in range(1<<(d-1)):
        if S & (S<<1):
            continue
        D = ((1<<d)-1)^S
        g[S.bit_count()] += sum((-1)**((D^T).bit_count())*z
                                for T,z in enumerate(flag) if T & ~D == 0)
    assert g == at(family(2,d),q//2)
    print("DIRECT", (q,d), "columns",len(pts),"flat counts",
          [ranks.count(i) for i in range(d+2)],"gamma",g,flush=True)

for q in (2,4):
    direct_binary(q,5)

# For each screened limit separately, isolate its gamma roots. Certify the
# combined finite polynomial for an entire tail of m, then Sturm-count every
# finite m below the threshold. No interlacing assumption on summands.
def tail_tests(rows):
    a = rows[-1]
    k = len(a)-1
    P = sp.Poly.from_list(a[::-1], t, domain=sp.ZZ)
    eps = sp.Rational(1,1000)
    while True:
        intervals = P.intervals(eps=eps)
        assert len(intervals) == k and all(n == 1 for _,n in intervals)
        I = [ab for ab,_ in intervals]
        if I[-1][1] <= 0 and all(A[1] < B[0] for A,B in zip(I,I[1:])):
            break
        eps /= 100
    tests = [[r[0] for r in rows],[r[-1] for r in rows]]
    for j,(A,B) in enumerate(zip(I,I[1:]),1):
        w = (A[1]+B[0])/2
        p,q = int(w.p),int(w.q)
        weights = [(-1)**(k-j)*p**i*q**(k-i) for i in range(k+1)]
        tests.append([sum(a*b for a,b in zip(wt,weights)) for wt in rows])
    assert all(f[-1] > 0 for f in tests)
    return tests

def positive_above(f,u):
    n = len(f)-1
    coeff = [sum(f[i]*comb(i,k)*u**(i-k) for i in range(k,n+1))
             for k in range(n+1)]
    return coeff[0] > 0 and min(coeff) >= 0

def sturm(P):
    S = P.sqf_part()
    seq = [S,S.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        q = seq[-1]
        z = -seq[-2].prem(q if q.LC() > 0 else -q)
        assert not z.is_zero
        seq.append(z.primitive()[1])
    def var(a):
        s = [i > 0 for i in a if i != 0]
        return sum(i != j for i,j in zip(s,s[1:]))
    return (S.degree(),var([(-1)**p.degree()*p.LC() for p in seq]),
            var([p.nth(0) for p in seq]),var([p.LC() for p in seq]))

seeds = (2,3,4,5,7,8,9,11,13,16,19,25,32)
for d in range(5,15):
    thresholds, prefixes = Counter(), Counter()
    for s in seeds:
        rows = family(s,d)
        tests = tail_tests(rows)
        for m in range(1,51):
            u = s**(m-1)
            if all(positive_above(f,u) for f in tests):
                thresholds[m] += 1
                break
            P = unGamma(at(rows,u),d)
            cert = sturm(P)
            prefixes[cert] += 1
            if cert[1]-cert[3] < cert[0]:
                print("FINITE HIT",(s,d,m),"ascending H*",P.all_coeffs()[::-1],
                      "Sturm",cert,flush=True)
        else:
            raise RuntimeError(("uncertified tail",s,d))
    print("ALL m",d,"first certified tail m histogram",dict(thresholds),
          "direct prefix Sturm histogram",dict(prefixes),flush=True)
```
