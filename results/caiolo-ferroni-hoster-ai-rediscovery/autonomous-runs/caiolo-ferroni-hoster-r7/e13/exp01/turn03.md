```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
from sympy import Poly, symbols, oo

x = symbols("x")

@cache
def gaussian(n, h, q):
    if h == 0 or h == n:
        return 1
    return gaussian(n-1, h-1, q) + q**h * gaussian(n-1, h, q)

@cache
def boolean_flags(j, mask):
    if not mask:
        return 1
    i = mask.bit_length()
    return comb(j, i) * boolean_flags(i, mask ^ (1 << (i-1)))

def search(q, p):
    pairs = [(u,v) for u in range(7) for v in range(7)]
    size = {(u,v): (q**u-1)//(q-1) + (p**v-1)//(p-1) for u,v in pairs}
    below = {(u,v): [((i,h), gaussian(u,i,q)*gaussian(v,h,p))
                     for i in range(u+1) for h in range(v+1) if (i,h)!=(u,v)]
             for u,v in pairs}

    @cache
    def span(t, j):
        if j < sum(t) or j > size[t]:
            return 0
        return comb(size[t],j) - sum(w*span(s,j) for s,w in below[t])

    @cache
    def split(t, k, j):
        low = sum(w*span(s,j) for s,w in below[t]+[(t,1)] if 0 <= j-sum(s) < k)
        sat = [(s,w) for s,w in below[t] if sum(s)+k == j <= size[s]]
        return low, sat

    @cache
    def flags(t, k, mask):
        if not mask:
            return 1
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        low, sat = split(t,k,j)
        return low*boolean_flags(j,rest) + sum(w*flags(s,k,rest) for s,w in sat)

    for t in pairs:
        if min(t)<2:
            continue
        for k in range(1,5):
            top = min(10, size[t], sum(t)+k)
            beta = [flags(t,k,I) for I in range(1 << (top-1))]
            for i in range(top-1):
                bit = 1 << i
                for I in range(len(beta)):
                    if I & bit:
                        beta[I] -= beta[I ^ bit]
            for R in range(5,top+1):
                full = (1 << (R-1))-1
                g = [0]*((R-1)//2+1)
                for S in range(1 << (R-2)):
                    if not S & (S << 1):
                        g[S.bit_count()] += beta[full ^ S]
                yield (*t,q,p,k,R), tuple(g)

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(1 for a,b in zip(signs,signs[1:]) if a != b)

probes = {5:[(1,4)], 6:[(25,256)], 7:[(11,256),(19,32)],
          8:[(5,256),(1,4)], 9:[(9,2048),(17,128),(31,32)],
          10:[(9,2048),(19,256),(7,16)]}
hist, misses, closest = Counter(), Counter(), {}
fields = [(2**m, 2**(s*m)) for m in (1,2,3) for s in (1,2,3,4)]
for q,p in fields:
    for par,g in search(q,p):
        R = par[-1]
        assert min(g)>0
        if R <= 6:
            c,b,a = g
            D = b*b-4*a*c
            ratio = Fraction(b*b,4*a*c)
            if R not in closest or ratio < closest[R][0]:
                closest[R] = (ratio,par,g,D)
            if D < 0:
                print("CANDIDATE (a,b,q,p,k,R), gamma, discriminant:",par,g,D,flush=True)
                raise SystemExit
            hist[R,"quadratic", (D>0)-(D<0)] += 1
        else:
            P = Poly.from_list(g[::-1],x,domain="ZZ").sqf_part()
            st = P.sturm()
            vm = variations([f.LC()*(-1)**f.degree() for f in st])
            v0 = variations([f.eval(0) for f in st])
            vp = variations([f.LC() for f in st])
            hist[R,P.degree(),vm,v0,vp] += 1
            if vm-v0 != P.degree():
                print("CANDIDATE (a,b,q,p,k,R), gamma, Sturm:",par,g,(P.degree(),vm,v0,vp),flush=True)
                raise SystemExit
        for i,(n,d) in enumerate(probes[R],1):
            value = sum(c*(-n)**j*d**(len(g)-1-j) for j,c in enumerate(g))
            if (-1)**i * value <= 0:
                misses[R,i] += 1
        if par in {(2,2,2,4,1,5),(3,3,2,4,1,6),(4,4,2,2,2,10)}:
            print("example (a,b,q,p,k,R), gamma:",par,g,flush=True)
    print("finished fields",q,p,flush=True)
print("exact root certificates:", sorted(hist.items()))
print("minimum gamma1^2/(4 gamma0 gamma2), parameters, gamma, discriminant:",closest)
print("failed separator signs:",sorted(misses.items()))
```
