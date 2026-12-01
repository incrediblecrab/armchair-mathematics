```python
from math import comb, gcd, isfinite
from functools import cache
from fractions import Fraction
from collections import Counter, defaultdict
import numpy as np

def gamma(H):
    d = len(H)-1
    assert H == H[::-1]
    g = []
    for i in range(d//2+1):
        g.append(H[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def direct(n1,n2,k,R,plane=False):
    # First summand is either a line or the seven nonzero binary triples.
    # Second summand is a projective line on n2 points.
    @cache
    def rk1(s):
        if not plane:
            return min(2,s.bit_count())
        span = {0}
        for v in range(1,8):
            if s & (1<<(v-1)):
                span |= {z^v for z in span}
        return len(span).bit_length()-1
    N = n1+n2
    ranks = []
    for s in range(1<<N):
        base = rk1(s & ((1<<n1)-1))+min(2,(s>>n1).bit_count())
        ranks.append(min(R,s.bit_count(),base+k))
    flats = [s for s,r in enumerate(ranks)
             if all(ranks[s | (1<<i)]>r for i in range(N) if not s & (1<<i))]
    H = {0:[1]}
    for s in flats:
        if s not in H:
            H[s] = [0]*ranks[s]
        mu = {}
        for t in flats:
            if s & t != s:
                continue
            if s==t:
                mu[t] = 1
                continue
            h = ranks[t]-ranks[s]
            c = [0]*(h+1)
            for w,m in mu.items():
                if w & t == w:
                    c[ranks[w]-ranks[s]] += m
            c[h] = mu[t] = -sum(c)
            sign = (-1)**h
            partial = 0
            K = []
            for v in c[:-1]:
                partial -= v
                K.append(sign*partial)
            assert K[-1]==sign*c[-1]
            row = H.setdefault(t,[0]*ranks[t])
            for i,v in enumerate(H[s]):
                for j,w in enumerate(K):
                    row[i+j] += v*w
    H = tuple(H[(1<<N)-1])
    return len(flats),H,gamma(H)

checks = {}
for a,b,q,p,k,R in [(2,2,2,4,1,5),(2,2,2,4,2,6),
                      (2,2,2,4,3,7),(3,2,2,2,1,6)]:
    obj = (a,b,q,p,k,R)
    nf,H,g = direct(7 if a==3 else q+1,p+1,k,R,a==3)
    print("literal kernel inversion (a,b,q,p,k,R), #flats, H ascending, gamma:",
          obj,nf,H,g,flush=True)
    checks[obj] = g

@cache
def G(n,h,q):
    if h==0 or h==n:
        return 1
    return G(n-1,h-1,q)+q**h*G(n-1,h,q)

@cache
def kernel(h,aug):
    d=h-1+aug
    return tuple((-1)**(h+1+i)*comb(d-i,i) for i in range(d//2+1))

def finish(rows,r,aug):
    out = [0]*((r-1+aug)//2+1)
    for j in range(r):
        for i,v in enumerate(rows[j]):
            for h,c in enumerate(kernel(r-j,aug)):
                out[i+h] += c*v
    return tuple(out)

@cache
def BF(j):
    if j==0:
        return (1,)
    return finish([[comb(j,l)*c for c in BF(l)] for l in range(j)],j,1)

def family(q,p,L=16):
    pairs = sorted(((u,v) for u in range(7) for v in range(7)),key=sum)
    pts,below,span = {},{},{}
    for t in pairs:
        u,v = t
        pts[t] = n = (q**u-1)//(q-1)+(p**v-1)//(p-1)
        below[t] = [((i,h),G(u,i,q)*G(v,h,p))
                    for i in range(u+1) for h in range(v+1) if (i,h)!=t]
        c = [comb(n,j) for j in range(L)]
        for s,w in below[t]:
            for j in range(sum(s),L):
                c[j] -= w*span[s][j]
        assert min(c)>=0 and not any(c[:sum(t)])
        span[t] = c
    for k in range(1,5):
        sat = {}
        for t in pairs:
            u,v = t
            h = u+v
            full = min(pts[t],h+k)
            needF = pts[t]>=h+k and full<L
            needH = min(t)>=2 and full>=5
            if not (needF or needH):
                continue
            low = [0]*L
            for s,w in below[t]+[(t,1)]:
                z = sum(s)
                for j in range(z,min(L,z+k)):
                    low[j] += w*span[s][j]
            rows = [[cnt*c for c in BF(j)] for j,cnt in enumerate(low)]
            for s,w in below[t]:
                if s in sat:
                    j = sum(s)+k
                    for i,c in enumerate(sat[s]):
                        rows[j][i] += w*c
            if needF:
                sat[t] = finish(rows,full,1)
            if needH:
                for r in range(5,min(L,full)+1):
                    yield (u,v,q,p,k,r),finish(rows,r,0)

fields = sorted({(2**m,2**(s*m)) for m in (1,2,3,4,8) for s in (1,2,3,4)}
                | {(2,3),(3,3),(3,5),(3,7),(4,7),(5,5),(5,9),(7,11),(9,27)})
records = defaultdict(list)
matched = set()
for q,p in fields:
    for obj,g in family(q,p):
        if obj in checks:
            assert checks[obj] == g
            matched.add(obj)
        if obj[-1]>=11:
            records[obj[-1]].append((obj,g))
assert matched == checks.keys()
print("literal kernel checks matched:",len(matched),flush=True)

def dyadic(l,h):
    n = 1
    while int(l*n)+1 >= h*n:
        n *= 2
    # Prefer a point away from both bounding roots.
    n *= 4
    return Fraction(int((l*h)**0.5*n+0.5),n)

for R,rows in sorted(records.items()):
    m = (R-1)//2
    lo = [0.0]*(m-1)
    hi = [float("inf")]*(m-1)
    for obj,g in rows:
        assert len(g)==m+1 and min(g)>0
        # Used only to propose rational probes. All certificates below are integer signs.
        z = np.roots([c/max(g) for c in reversed(g)])
        if any(abs(t.imag)>1e-8*max(1,abs(t.real)) or t.real>=0 for t in z):
            from sympy import Poly, symbols, oo
            P=Poly.from_list(g[::-1],symbols("t"),domain="ZZ").sqf_part()
            print("numerical isolation issue",obj,g,P.count_roots(-oo,0),P.degree(),flush=True)
            continue
        mag = sorted(-t.real for t in z)
        lo = [max(v,t) for v,t in zip(lo,mag[:-1])]
        hi = [min(v,t) for v,t in zip(hi,mag[1:])]
    if not all(l<h and isfinite(h) for l,h in zip(lo,hi)):
        print("no common numerical probes",R,lo,hi,flush=True)
        continue
    pr = [dyadic(l,h) for l,h in zip(lo,hi)]
    if R==11:
        pr = list(map(Fraction,("9/4096","23/512","1/4","23/16")))
    if R==12:
        pr = list(map(Fraction,("17/16384","7/256","5/32","11/16")))
    misses = Counter()
    for obj,g in rows:
        for i,t in enumerate(pr,1):
            n,d = t.numerator,t.denominator
            v = sum(c*(-n)**j*d**(m-j) for j,c in enumerate(g))
            if (-1)**i*v <= 0:
                misses[i] += 1
                if misses[i]==1:
                    print("separator miss",obj,i,str(t),g,flush=True)
    print("rank, #tuples, rational probes, failed sign counts:",
          R,len(rows),list(map(str,pr)),dict(misses),flush=True)
```
