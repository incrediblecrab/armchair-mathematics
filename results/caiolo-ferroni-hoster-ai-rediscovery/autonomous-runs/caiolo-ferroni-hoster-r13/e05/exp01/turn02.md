```python
import binary_triple_sha9csfa as b
from collections import Counter
from fractions import Fraction
from functools import cache

# Split the common intersection as T0 + F_2^m. A flag of proper flats
# projects into F_2^m with image of dimension i <= r-1 (use its largest
# member). For a specified i-dimensional image, all flags are already
# inside V0 + F_2^i, where their span tests are unchanged. The empty
# flag has image zero. Thus Theorem 4.9 gives, as a polynomial identity,
# G_m = sum_i Gaussian(m,i;2) W_i, with W_i independent of m.
b.BITS = 384
b.X = 1 << b.BITS
b.geom = [(b.X**(j+1)-1)//(b.X-1) for j in range(25)]
b.sums.cache_clear()

@cache
def gaussian(n,k):
    if k<0 or k>n:
        return 0
    if k==0 or k==n:
        return 1
    return gaussian(n-1,k-1)+(1<<k)*gaussian(n-1,k)

def atminus(p,t):
    a,d = t.numerator,t.denominator
    v = p[-1]
    den = 1
    for c in p[-2::-1]:
        den *= d
        v = c*den-a*v
    return v

grid = sorted({Fraction(j,16)*Fraction(2)**e
               for e in range(-14,12) for j in range(16,32)})

def separators(polys,d):
    if not all(p[0]>0 and len(p)==d+1 and p[-1]>0 for p in polys):
        return None
    sep = []
    for t in grid:
        s = (-1)**(1+len(sep))
        if all(s*atminus(p,t)>0 for p in polys):
            sep.append(t)
            if len(sep)==d-1:
                return tuple(sep)
    return None

seeds = [c for c in b.cores(4) if all(2<=b.dim(c)-j<=4 for j in b.dims(c)[0])]
for r in range(7,13):
    R = r-1
    d = R//2
    allw = []
    blocks = []
    zeros = 0
    fails = []
    passports = Counter()
    for core in seeds:
        n0 = max(8,r,b.dim(core))
        w = []
        for m in range(R+2):
            c = core[:7]+(n0-b.dim(core)+m,core[8])
            assert b.spanned(c)
            g = b.gamma(b.chow(c,r))
            new = tuple(a-sum(gaussian(m,i)*p[j] for i,p in enumerate(w))
                        for j,a in enumerate(g))
            if m==R+1:
                assert not any(new)
                continue
            w.append(new)
            if not any(new):
                zeros += 1
                continue
            allw.append(new)
        blocks.append(w)
    sep = separators(allw,d)
    print("r,cores,nonzero weights,zero weights,common separators:",
          r,len(seeds),len(allw),zeros,sep,flush=True)
    if sep is None:
        for core,w in zip(seeds,blocks):
            pp = [p for p in w if any(p)]
            s = separators(pp,d)
            if s is None:
                fails.append(core)
                for p in pp:
                    passports[b.sturm(p)] += 1
        print("cores without grid certificate:",len(fails),"first:",fails[:2],
              "individual Sturm profiles there:",sorted(passports.items()),flush=True)
```
