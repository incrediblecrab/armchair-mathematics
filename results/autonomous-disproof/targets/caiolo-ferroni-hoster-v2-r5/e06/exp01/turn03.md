```python
from functools import lru_cache
from math import gcd
from struct import unpack
from time import monotonic

# Self-contained: the runner does not preserve the previous working directory.
SEEDS = {"point": (1,), "AG": (1,8,28,56,14,56,84,168)}
def beta(f):
    b = list(f)
    h = 1
    while h < len(b):
        for i in range(len(b)):
            if i & h:
                b[i] -= b[i ^ h]
        h *= 2
    return b

def lift(p, shift):
    h = len(p)
    n = h.bit_length()
    out = [0]*(2*h)
    out[::2] = p
    for i,v in enumerate(p):
        out[h+i] += v << (n*shift)
    for a in range(1,n):
        b = 1 << (a-1)
        z = a*shift
        for i in range(0,h,2*b):
            j = 2*i+b
            for k in range(b):
                out[j+k] += (p[i+k]+p[i+b+k]) << z
    return out

@lru_cache(None)
def groups(k):
    top = (1 << (k-1))-1
    ans = [[] for _ in range((k-1)//2+1)]
    for s in range(1 << (k-2)):
        if not s & (s << 1):
            ans[s.bit_count()].append(top ^ s)
    return ans

def digits(x):
    n = (x.bit_length()+31)//32
    return unpack("<%dI"%n, x.to_bytes(4*n,"little"))

def primitive(a):
    g = gcd(*a)
    return [v//g for v in a] if g>1 else a

def sturm(g):
    assert min(g)>0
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

@lru_cache(None)
def edge_test(lc):
    return sturm(lc)

def families(seed,e):
    def walk(p,w,jumped):
        r = len(p).bit_length()
        if r>=5 and (e==1 or jumped):
            yield r,w,p
        if r<11:
            for a in ((0,1) if e==1 else ((0,e) if jumped else (0,1,e))):
                yield from walk(lift(p,32*a),w+(a,),jumped or a==e)
    yield from walk(beta(SEEDS[seed]),(),False)

def search(seed,e):
    start = monotonic()
    objs = polys = equal = strict = repeated_edges = repeated_grid = 0
    degrees = [0]*6
    logs = (1,2,4)
    for r,w,p in families(seed,e):
        objs += 1
        for k in range(5,r+1):
            polys += 1
            rows = [digits(sum(p[i] for i in group)) for group in groups(k)]
            ds = [len(v)-1 for v in rows]
            lc = [v[-1] for v in rows]
            d = len(lc)-1
            degrees[d] += 1
            for i in range(1,d):
                gap = 2*ds[i]-ds[i-1]-ds[i+1]
                if gap<0 or (gap==0 and i*(d-i)*lc[i]**2 <
                             (i+1)*(d-i+1)*lc[i-1]*lc[i+1]):
                    raise RuntimeError(("asymptotic Newton",seed,e,w,k,i,ds,lc))
                equal += gap==0
                strict += gap>0
            j = 0
            while j<d:
                end = j+1
                while end<d and ds[end+1]-ds[end]==ds[j+1]-ds[j]:
                    end += 1
                n,sf = edge_test(tuple(lc[j:end+1]))
                if n<sf:
                    raise RuntimeError(("nonreal limiting edge",seed,e,w,k,j,end,ds,lc))
                repeated_edges += sf<end-j
                j = end
            for h in logs:
                g = tuple(sum(c << (h*i) for i,c in enumerate(v) if c) for v in rows)
                ok = all(i*(d-i)*g[i]**2 >= (i+1)*(d-i+1)*g[i-1]*g[i+1]
                         for i in range(1,d))
                n,sf = sturm(g)
                if not ok or n<sf:
                    raise RuntimeError(("concrete hit",seed,e,w,k,h,g,ok,n,sf))
                repeated_grid += sf<d
            if seed=="AG" and e==2 and w==(1,0,1,0,2,0,2) and k==9:
                print("checkpoint AG e=2, (1,0,1,0,2,0,2), k=9:",
                      "degrees",ds,"lc",lc,"G(.;q=2)",
                      tuple(sum(c<<i for i,c in enumerate(v)) for v in rows),flush=True)
    print("DONE",seed,e,"words",objs,"G families",polys,"by degree",degrees,
          "second differences zero/positive",equal,strict,
          "repeated edge/grid counts",repeated_edges,repeated_grid,
          "q=2,4,16; seconds",round(monotonic()-start,1),flush=True)

for e in (1,2,4):
    for seed in ("AG","point"):
        search(seed,e)
```
