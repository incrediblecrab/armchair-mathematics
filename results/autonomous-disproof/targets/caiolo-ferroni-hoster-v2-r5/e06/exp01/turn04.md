```python
from functools import lru_cache
from math import gcd, frexp, ldexp, sqrt
from collections import Counter
from time import monotonic
from struct import unpack
import numpy as np

def beta(f):
    b = list(f)
    h = 1
    while h < len(b):
        for i in range(len(b)):
            if i & h:
                b[i] -= b[i^h]
        h *= 2
    return b

def lift(p,a):
    h = len(p)
    n = h.bit_length()
    out = [0]*(2*h)
    out[::2] = p
    for i,v in enumerate(p):
        out[h+i] += v << (32*n*a)
    for j in range(1,n):
        b = 1 << (j-1)
        z = 32*a*j
        for i in range(0,h,2*b):
            for k in range(b):
                out[2*i+b+k] += (p[i+k]+p[i+b+k]) << z
    return out

@lru_cache(None)
def groups(k):
    top = (1 << (k-1))-1
    ans = [[] for _ in range((k-1)//2+1)]
    for s in range(1 << (k-2)):
        if not s & (s<<1):
            ans[s.bit_count()].append(top^s)
    return ans

def families(seed,e):
    init = (1,) if seed=="point" else (1,8,28,56,14,56,84,168)
    def walk(p,w,jumped):
        r = len(p).bit_length()
        if r>=5 and (e==1 or jumped):
            yield r,w,p
        if r<11:
            for a in ((0,1) if e==1 else ((0,e) if jumped else (0,1,e))):
                yield from walk(lift(p,a),w+(a,),jumped or a==e)
    yield from walk(beta(init),(),False)

def dyadic(x):
    m,k = frexp(x)
    a = round(m*1024)
    b = 1 << max(10-k,0)
    a <<= max(k-10,0)
    g = gcd(a,b)
    return a//g,b//g

@lru_cache(None)
def separators(poly):
    n = len(poly)-1
    if n==1:
        return ()
    # Numerical values only propose rationals. The following sign and
    # ordering checks are the certificate for the exact edge polynomial.
    roots = sorted(abs(z) for z in np.roots(poly[::-1]))
    ans = tuple(dyadic(sqrt(a*b)) for a,b in zip(roots,roots[1:]))
    for i,(a,b) in enumerate(ans,1):
        assert (-1)**i*sum(c*(-a)**j*b**(n-j) for j,c in enumerate(poly))>0
    assert all(a*v<b*u for (a,b),(u,v) in zip(ans,ans[1:]))
    return ans

@lru_cache(32768)
def anchors(ds,lc):
    d = len(ds)-1
    result = []
    left = 0
    while left<d:
        right = left+1
        slope = ds[right]-ds[left]
        while right<d and ds[right+1]-ds[right]==slope:
            right += 1
        for a,b in separators(lc[left:right+1]):
            result.append((2*slope,a,b))
        if right<d:
            nxt = ds[right+1]-ds[right]
            assert slope>nxt
            a,b = dyadic(sqrt(lc[right-1]/lc[right+1]))
            result.append((slope+nxt,a,b))
        left = right
    spec = []
    for i,(s,a,b) in enumerate(result,1):
        # t=-(a/b) q^(-s/2); divide by the largest power of sqrt(q).
        pw = [2*v-s*j for j,v in enumerate(ds)]
        top = max(pw)
        w = [a**j*b**(d-j) for j in range(d+1)]
        lead = sum((1 if (i-j)%2==0 else -1)*v*w[j]
                   for j,v in enumerate(lc) if pw[j]==top)
        assert lead>0
        bad = tuple((j,top-pw[j],w[j]) for j in range(d+1) if (i-j)%2)
        spec.append((lead,bad))
    assert len(spec)==d-1
    return spec

def cutoff(rows):
    ds = tuple(len(v)-1 for v in rows)
    lc = tuple(v[-1] for v in rows)
    spec = anchors(ds,lc)
    if max(ds)==0:
        return 0
    M = 1<<64
    for h in (2,4,6,8,10,12,16,20,24,32,48,64,96):
        # For q >= 2^h, U_j/M bounds g_j(q)/q^ds[j] - lc[j].
        # The total of all nonnegative coefficients at q=1 is < 2^29.
        U = []
        n = 64//h
        for v in rows:
            m = min(n,len(v)-1)
            u = sum(v[-1-z] << (64-h*z) for z in range(1,m+1))
            if len(v)-1>n:
                u += ((1<<29)+(1 << (h*(n+1)-64))-1) >> (h*(n+1)-64)
            U.append(u)
        for lead,bad in spec:
            err = 0
            for j,gap,w in bad:
                if gap==0:
                    err += w*U[j]
                else:
                    s = (h//2)*gap
                    v = lc[j]*M+U[j]
                    err += w*(((v-1)>>s)+1)
            if lead*M <= err:
                break
        else:
            return h
    raise AssertionError(("tail cutoff",ds,lc))

def primitive(a):
    g = gcd(*a)
    return [v//g for v in a] if g>1 else a

def sturm(g):
    d = len(g)-1
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,d+1)])
    while len(b)>1:
        u,v = b[-1],a[-1]
        z,uv,uu = a[-2]*u-v*b[-2],u*v,u*u
        c = [z*b[j]+(uv*b[j-1] if j else 0)-uu*a[j]
             for j in range(len(b)-1)]
        if c[-1]<=0:
            import sympy as sp
            t = sp.Symbol("t")
            sf = sp.Poly.from_list(list(reversed(g)),t,domain="ZZ").sqf_part()
            return int(sf.count_roots(-sp.oo,0)),int(sf.degree())
        a,b = b,primitive(c)
    return d,d

def search(seed,e):
    count = Counter()
    grid = Counter()
    start = monotonic()
    largest = -1
    for r,w,p in families(seed,e):
        for k in range(5,r+1):
            rows = []
            for group in groups(k):
                v = sum(p[i] for i in group)
                n = (v.bit_length()+31)//32
                rows.append(unpack("<%dI"%n,v.to_bytes(4*n,"little")))
            hcut = cutoff(rows)
            count[hcut] += 1
            if hcut>largest:
                largest,wit = hcut,(w,k)
            for h in range(1,hcut):
                if h in (1,2,4):  # already certified in turns 1 and 3
                    continue
                g = tuple(sum(c << (h*i) for i,c in enumerate(v) if c) for v in rows)
                n,sf = sturm(g)
                if n<sf:
                    print("HIT",seed,e,w,k,h,g,n,sf,flush=True)
                    return
                grid[h] += 1
    print(seed,e,"tail log2 thresholds",sorted(count.items()),
          "additional finite Sturm counts",sorted(grid.items()),
          "first worst",wit,"seconds",round(monotonic()-start,1),flush=True)

for seed in ("AG","point"):
    search(seed,8)
```
