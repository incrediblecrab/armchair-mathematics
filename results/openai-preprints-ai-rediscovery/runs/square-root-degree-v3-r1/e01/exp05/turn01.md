```python
import itertools as it, math, collections, time
from functools import lru_cache
import numpy as np

def halves(v):
    a = list(v)
    m = len(a)-1
    l, r = [], []
    for j in range(m+1):
        l.append(a[0] << (m-j))
        r.append(a[-1] << (m-j))
        a = [x+y for x,y in zip(a,a[1:])]
    return l, r[::-1]

def isolate(h, v, D, d, k=0, j=0):
    # h: integer-scaled crossing polynomial, v/D: Bernstein controls of R'.
    # Current closed interval [k/2^j,(k+1)/2^j]; ignore global endpoints.
    if max(v)**2 <= d*D**2:
        return None
    if h[0] == 0 and k and v[0]**2 > d*D**2:
        return ("point", k, j, v[0], D)
    if h[-1] == 0 and k+1 < 2**j and v[-1]**2 > d*D**2:
        return ("point", k+1, j, v[-1], D)
    if min(h) >= 0 or max(h) <= 0:
        return None
    if h[0]*h[-1] < 0 and min(v) > 0 and min(v)**2 > d*D**2:
        return ("interval", k, j, min(v), D)
    if j >= 24:
        return ("unresolved", k, j)
    hl, hr = halves(h)
    vl, vr = halves(v)
    E = D << (len(v)-1)
    a = isolate(hl,vl,E,d,2*k,j+1)
    if a and a[0] != "unresolved": return a
    return isolate(hr,vr,E,d,2*k+1,j+1) or a

def search(width, dims):
    start = time.monotonic()
    n = width*dims
    pts = list(it.product(range(width+1), repeat=dims))
    N = len(pts)
    B = np.array([[math.prod(math.comb(y,x)*(-1)**(y-x) if x<=y else 0
                              for x,y in zip(a,b)) for b in pts] for a in pts],np.int32)
    W = np.zeros((N,n+1),np.int32)
    for i,a in enumerate(pts):
        W[i,sum(a)] = math.prod(math.comb(width,x) for x in a)
    degs = np.array([sum(a) for a in pts])
    D = math.lcm(n,*(math.comb(n,k) for k in range(n+1)))
    scales = np.array([D//math.comb(n,k) for k in range(n+1)],np.int64)
    rows = [r[::-1] for r in it.combinations_with_replacement(range(width+2),width+1)]
    if dims == 2:
        tables = iter(rows)
    else:
        tails = {r:[s for s in rows if all(y<=x for x,y in zip(r,s))] for r in rows}
        def gen(r, extra, prefix):
            if not extra:
                yield prefix
            else:
                for s in tails[r]: yield from gen(s, extra-1, prefix+s)
        tables = (t for r in rows for t in gen(r,width,r))
    @lru_cache(None)
    def both(d,b):
        v = [n*(y-x) for x,y in zip(b,b[1:])]
        if max(v)**2 <= d*D**2: return (None,None)
        return tuple(isolate([bk-D*(n-k if anti else k)//n for k,bk in enumerate(b)],v,D,d)
                     for anti in (False,True))
    hist, hits = collections.Counter(), collections.Counter()
    while batch := list(it.islice(tables,2048)):
        F = (np.arange(width+1) >= np.array(batch)[:,:,None]).reshape(-1,N).astype(np.int32)
        dvec = ((F @ B != 0)*degs).max(axis=1)
        hist.update(map(int,dvec))
        ids = np.where((dvec>0)&(dvec<n))[0]
        controls = (F[ids] @ W)*scales
        for idx,b in zip(ids,controls):
            d = int(dvec[idx])
            for anti,res in enumerate(both(d,tuple(map(int,b)))):
                if res:
                    key = (anti,res[0])
                    hits[key] += 1
                    if hits[key] <= 2:
                        print("width,dims,d,anti,thresholds,certificate:",width,dims,d,anti,
                              batch[idx],res,flush=True)
    print("summary",width,dims,"degree histogram",sorted(hist.items()),"hits",dict(hits),
          "cache",both.cache_info(),"seconds",round(time.monotonic()-start,1),flush=True)
    both.cache_clear()

search(8,2)
search(3,3)
```
