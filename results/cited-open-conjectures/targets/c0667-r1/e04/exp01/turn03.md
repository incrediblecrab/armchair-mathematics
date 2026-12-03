```python
# Self-contained: the runner does not preserve the previous turn's /tmp.
import itertools, functools, math, time
from collections import Counter
import numpy as np
import sympy as sp

S = 1 << 38
BASE = 1 << 40
MASK = BASE - 1
# Certified ceil(2^38 G_n) from turn 1; each entry uses the best same-order comet.
U = dict(enumerate((377499929,188745572,94372121,47185961,23592966,
                    11796481,5898241,2702160,1208443,540432,241689,
                    108087,48338,21618),21))
expected = (0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,
            32973,87811,235381,634847)
x = sp.Symbol("x")

def coeff(f):
    a = []
    while f:
        m = f & MASK
        a.append(-m if len(a)&1 else m)
        f >>= 40
    return a

def signval(c,p):
    y = p*p
    v = c[0]
    for j in range(1,len(c)):
        v = v*y + (c[j] << (76*j))
    return v

@functools.cache
def rad(f):
    c = coeff(f)
    if len(c)==1:
        return (0,0)
    z = -c[1] if len(c)==2 else max(np.roots(c).real)
    mid = round(S*math.sqrt(z))
    for pad in (2,16,256,4096,65536):
        a,b = max(0,mid-pad),mid+pad
        if signval(c,a)>0 or signval(c,b)<0:
            continue
        dc = c
        while len(dc)>1:
            d = len(dc)-1
            dc = [t*(d-i) for i,t in enumerate(dc[:-1])]
            if signval(dc,b)<=0:
                break
        else:
            return a,b
    (a,b),_ = sp.Poly.from_list(c,gens=x).intervals(eps=sp.Rational(1,S*S))[-1]
    return int(sp.floor(S*sp.sqrt(a))),int(sp.ceiling(S*sp.sqrt(b)))

pool = {}
def rooted(h):
    if h==1:
        yield (1,1,2)
        return
    def rec(left,smin,imin,f,d,w):
        for s in itertools.chain(range(smin,left//2+1),(left,)):
            start = imin if s==smin else 0
            rows = pool[s]
            for i in range(start,len(rows)):
                g,e,u = rows[i]
                F = f*g + BASE*d*e
                D = d*g
                W = (w << (2*s)) | u
                if s==left:
                    yield F,D,W<<1
                else:
                    yield from rec(left-s,s,i,F,D,W)
    yield from rec(h-1,1,0,1,1,1)

# A portable survivor is (order, preorder parentheses word as an integer,
# largest eligible n). The first eligible n is max(21,2*order).
portable = []
splits = {n:Counter() for n in U}
for h in range(1,18):
    start = time.monotonic()
    ns = list(range(max(21,2*h),35))
    umax = U[ns[0]]
    keep = []
    survivors = []
    total = 0
    for f,d,w in rooted(h):
        total += 1
        if h<17:
            keep.append((f,d,w))
        a,b = rad(f)
        ext = f + BASE*d
        # A negative characteristic polynomial here implies a still larger
        # positive root; this suffices to discard without estimating rho(ext).
        if signval(coeff(ext),b+umax)<0:
            continue
        c,e = rad(ext)
        eligible = [n for n in ns if c-b<U[n]]
        if eligible:
            survivors.append((w,eligible[-1]))
            for n in eligible:
                splits[n][h] += 1
    assert total==expected[h], (h,total)
    pool[h] = keep
    portable.extend((h,w,n) for w,n in survivors)
    print("h",h,"tested",total,"portable (word,last n)",survivors,
          "seconds",round(time.monotonic()-start,1),flush=True)

for n,counts in splits.items():
    print("n",n,"only remaining (h,n-h,number of roots)",
          [(h,n-h,c) for h,c in sorted(counts.items())])
print("largest complementary order required",
      max(n-h for n,counts in splits.items() for h in counts))
```
