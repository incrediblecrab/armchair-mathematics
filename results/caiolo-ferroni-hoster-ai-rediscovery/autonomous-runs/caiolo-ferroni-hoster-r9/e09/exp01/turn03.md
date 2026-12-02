```python
from math import comb, factorial
from functools import lru_cache
import sympy as sp

# Independent localization: group maximal flags by their cover sizes and
# average the paper's minimum-label EL-labeling over ground-set orders.
# Read a flag backwards. The first group has size m; the remaining groups
# are singletons, except possibly one pair at reversed position J.
# Descents of the reversed minima are exactly ascents of the original labels.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def euler(r):
    p = (1,)
    for m in range(1,r):
        p = tuple((j+1)*(p[j] if j<len(p) else 0)
                  +(2*(m+1-2*j)*p[j-1] if j else 0)
                  for j in range(m//2+1))
    return p

def cumrows(rows):
    v = [0]*len(rows[0])
    out = [tuple(v)]
    for p in rows:
        v = [a+b for a,b in zip(v,p)]
        out.append(tuple(v))
    return out

@lru_cache(None)
def flagrows(r,J):
    # e_i = number of letters from groups > i before the first i in the
    # subword on groups >= i.  A descent at i means e_i > e_(i+1).
    # Inserting group i into the suffix independently gives its weights.
    d = (r-1)//2
    one = (1,)+(0,)*d
    p = q = [one]
    s = 1+int(J==r)
    for i in range(r-1,1,-1):
        a = 1+int(J==i)
        pp,qq = cumrows(p),cumrows(q)
        p,q = [],[]
        for h in range(s+1):
            k = min(h,len(pp)-1)
            w = C(s+a-h-1,a-1)
            nd = tuple(w*(z-y) for z,y in zip(pp[-1],pp[k]))
            q.append(nd)
            p.append(tuple(nd[j]+(w*qq[k][j-1] if j else 0) for j in range(d+1)))
        s += a
    pp = cumrows(p)
    # First comparison must be a non-descent. Coefficients in C(m-1,k)
    # follow from C(m-1+s-h,s-h) = sum_k C(m-1,k) C(s-h,k).
    tails = [tuple(a-b for a,b in zip(pp[-1],pp[min(h,len(p))]))
             for h in range(s+1)]
    return [tuple(sum(C(s-h,k)*v[j] for h,v in enumerate(tails))
                  for j in range(d+1)) for k in range(s+1)]

def flagvalue(r,J,m):
    rows = flagrows(r,J)
    return tuple(sum(C(m-1,k)*v[j] for k,v in enumerate(rows))
                 for j in range(len(rows[0])))

def mixedcheck(r,n,blocks):
    # Count hyperplanes directly, then flags of each possible last circuit step.
    from itertools import combinations
    from fractions import Fraction as F
    from collections import Counter
    counts = Counter()
    for size in (r-1,r):
        for H in map(frozenset,combinations(range(n),size)):
            if size==r-1 and all(len(B-H)>=2 for B in blocks):
                counts[0] += factorial(r-1)
            if size==r:
                for B in blocks:
                    if B<=H:
                        b=len(B)
                        for j in range(b-1,r):
                            counts[r+1-j] += C(j-1,b-2)*factorial(r-b)*factorial(b)//2
    g = [F(0)]*((r-1)//2+1)
    for J,flags in counts.items():
        m = n-r+int(J==0)
        words = factorial(n)//(factorial(m)*(2 if J else 1))
        g = [x+F(flags*z,words) for x,z in zip(g,flagvalue(r,J,m))]
    return dict(sorted(counts.items())),tuple(g)

flags,g = mixedcheck(7,9,[frozenset(range(3)),frozenset(range(3,9))])
assert g == (10,823,4209,1353)
print("independent EL computation: reversed pair position -> flag count",flags,
      "gamma",tuple(map(int,g)),flush=True)

t = sp.symbols("t")
def wp(x,d):
    a,b = map(int,sp.fraction(x))
    return tuple(a**i*b**(d-i) for i in range(d+1))
def dot(p,w):
    return sum(a*b for a,b in zip(p,w))

for r in range(7,37):
    d = (r-1)//2
    assert flagrows(r,0)[0] == euler(r)
    small = sp.Poly.from_list(euler(r-2)[::-1],t)
    ints = small.intervals(eps=sp.Rational(1,2**(r+20)))
    assert len(ints)==d-1 and all(m==1 and h<0 for (l,h),m in ints)
    pairs = [(wp(l,d),wp(h,d)) for (l,h),_ in reversed(ints)]
    rows = [(J,k,v) for J in [0,*range(2,r+1)]
            for k,v in enumerate(flagrows(r,J)) if any(v)]
    bad = []
    data = []
    for J,k,v in rows:
        z = (v[0],*(min((-1)**j*dot(v,l),(-1)**j*dot(v,h))
                     for j,(l,h) in enumerate(pairs,1)),v[-1])
        data.append(z)
        if min(z)<=0:
            bad.append((J,k,tuple(i for i,a in enumerate(z) if a<=0)))
    print("r",r,"EL/Newton vectors",len(rows),"vectors missing strict E_(r-2) signs",
          len(bad),"first",bad[:5],"endpoint minima",
          (min(v[0] for v in data),min(v[-1] for v in data)),flush=True)
    if bad and r<=10:
        print("  failed columns by reversed pair position",
              [(J,sorted({i for jj,k,ii in bad if J==jj for i in ii}))
               for J in sorted({jj for jj,k,ii in bad})])
```
