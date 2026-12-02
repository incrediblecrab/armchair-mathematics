```python
from functools import lru_cache
from math import frexp, gcd, sqrt
from struct import unpack
from collections import Counter
from time import monotonic
import numpy as np

def beta(f):
    b = list(f)
    h = 1
    while h < len(b):
        for i in range(len(b)):
            if i & h:
                b[i] -= b[i ^ h]
        h *= 2
    return b

def lift(p, e):
    h = len(p)
    n = h.bit_length()
    out = [0]*(2*h)
    out[::2] = p
    for i, v in enumerate(p):
        out[h+i] += v << (32*n*e)
    for a in range(1,n):
        b = 1 << (a-1)
        z = 32*a*e
        for i in range(0,h,2*b):
            j = 2*i+b
            for k in range(b):
                out[j+k] += (p[i+k]+p[i+b+k]) << z
    return out

@lru_cache(None)
def groups(k):
    top = (1 << (k-1))-1
    g = [[] for _ in range((k-1)//2+1)]
    for s in range(1 << (k-2)):
        if not s & (s << 1):
            g[s.bit_count()].append(top ^ s)
    return g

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

def dyadic(z):
    m,k = frexp(z)
    a = round(m*1024) << max(0,k-10)
    b = 1 << max(0,10-k)
    g = gcd(a,b)
    return a//g,b//g

@lru_cache(None)
def edge_anchors(poly):
    if len(poly)==2:
        return ()
    # Floating point only proposes rationals; the signs are checked exactly.
    roots = sorted(abs(z) for z in np.roots(poly[::-1]))
    ans = tuple(dyadic(sqrt(a*b)) for a,b in zip(roots,roots[1:]))
    for i,(a,b) in enumerate(ans,1):
        assert (-1)**i * sum(c*(-a)**j*b**(len(poly)-1-j)
                             for j,c in enumerate(poly)) > 0
    return ans

@lru_cache(32768)
def anchors(D,L):
    d = len(D)-1
    triples = []
    left = 0
    while left<d:
        end = left+1
        slope = D[end]-D[left]
        while end<d and D[end+1]-D[end]==slope:
            end += 1
        triples.extend((2*slope,a,b) for a,b in edge_anchors(L[left:end+1]))
        if end<d:
            nxt = D[end+1]-D[end]
            assert slope>nxt
            a,b = dyadic(sqrt(L[end-1]/L[end+1]))
            triples.append((slope+nxt,a,b))
        left = end
    assert len(triples)==d-1
    data = []
    for i,(s,a,b) in enumerate(triples,1):
        ex = [2*v-s*j for j,v in enumerate(D)]
        E = max(ex)
        m = max(0,s*d)
        wt = [a**j*b**(d-j) for j in range(d+1)]
        leadpos = sum(wt[j]*L[j] for j in range(i%2,d+1,2) if ex[j]==E)
        bad = [(j,wt[j],m-s*j) for j in range((i+1)%2,d+1,2)]
        data.append((E+m,leadpos,bad))
    return triples,data

def covers_tail(spec,h,g):
    # y=sqrt(q), y0=2^(h/2). At t=-(a/b)y^(-s), keep only
    # positive terms of highest y-degree E. Every opposing term
    # divided by y^E is nonincreasing for y>=y0.
    triples,data = spec
    z = h//2
    for (sp,ap,bp),(s,a,b) in zip(triples,triples[1:]):
        assert sp >= s
        if ap*b >= (a*bp) << (z*(sp-s)):
            return False
    return all((lp << (z*em)) > sum((w*g[j]) << (z*power) for j,w,power in bad)
               for em,lp,bad in data)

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
        c = [z*b[j]+(uv*b[j-1] if j else 0)-uu*a[j] for j in range(len(b)-1)]
        if c[-1]<=0:
            import sympy as sp
            t = sp.Symbol("t")
            sf = sp.Poly.from_list(list(reversed(g)),t,domain="ZZ").sqf_part()
            return int(sf.count_roots(-sp.oo,0)),int(sf.degree())
        a,b = b,primitive(c)
    return d,d

def search(seed,e):
    start = monotonic()
    tails = Counter()
    grid = Counter()
    for r,w,p in families(seed,e):
        for k in range(5,r+1):
            rows = []
            for group in groups(k):
                v = sum(p[i] for i in group)
                n = (v.bit_length()+31)//32
                rows.append(unpack("<%dI"%n,v.to_bytes(4*n,"little")))
            D = tuple(len(v)-1 for v in rows)
            L = tuple(v[-1] for v in rows)
            spec = anchors(D,L)
            cache = {}
            def ev(h):
                if h not in cache:
                    cache[h] = tuple(sum(c << (h*j) for j,c in enumerate(v) if c)
                                     for v in rows)
                return cache[h]
            for hc in (2,4,6,8,10,12,16,20,24,32,48):
                if covers_tail(spec,hc,ev(hc)):
                    break
            else:
                raise RuntimeError(("uncertified tail",seed,e,w,k,D,L))
            tails[hc] += 1
            for h in range(1,hc):
                if h in (1,2,4):
                    continue  # exact Sturm counts in turns 1 and 3
                g = ev(h)
                n,sf = sturm(g)
                if n != len(g)-1:
                    raise RuntimeError(("grid exception",seed,e,w,k,h,g,n,sf))
                grid[h] += 1
    print(seed,e,"tail log2 thresholds",sorted(tails.items()),
          "additional finite Sturm counts",sorted(grid.items()),
          "seconds",round(monotonic()-start,1),flush=True)

for e in (1,2,4,8):
    for seed in ("AG","point"):
        search(seed,e)
```
