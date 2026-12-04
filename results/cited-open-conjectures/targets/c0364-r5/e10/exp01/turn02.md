```python
from pathlib import Path
import json, time
from collections import Counter

work = Path("/tmp/ktt-ray-wc03b8y1")
src = r'''
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import accumulate

lib = C.CDLL(find_library("isl"))
P, I, L = C.c_void_p, C.c_int, C.c_long

def bind(name, result, *args):
    f = getattr(lib, "isl_" + name)
    f.restype, f.argtypes = result, list(args)
    return f

ctx = bind("ctx_alloc", P)()
read = bind("set_read_from_str", P, P, C.c_char_p)
detect = bind("set_detect_equalities", P, P)
subset = bind("set_is_subset", I, P, P)
sample = bind("set_sample_point", P, P)
coord = bind("point_get_coordinate_val", P, P, I, I)
num = bind("val_get_num_si", L, P)
vfree = bind("val_free", P, P)
pfree = bind("point_free", P, P)
sfree = bind("set_free", P, P)

def tup(h):
    return tuple(tuple(p) for p in h)

def repeat(h,m):
    return tuple(tuple(a for a in p for _ in range(m)) for p in h)

@cache
def layout(n):
    keys = [(r,j) for r in range(2,n) for j in range(1,r)]
    idx = {k:i for i,k in enumerate(keys)}
    rh = []
    def add(*terms):
        a, edge = {}, []
        for sign,r,j in terms:
            j = min(j,r)
            if (r,j) in idx:
                i = idx[r,j]
                a[i] = a.get(i,0) + sign
            else:
                edge.append((sign,r,j))
        rh.append((tuple(sorted((i,x) for i,x in a.items() if x)), edge))
    for r in range(1,n+1):
        for j in range(1,r+1):
            # H(r,j) is the size of the first r rows after adding letters <=j.
            add((1,r,j),(-1,r,j-1),(-1,r-1,j),(1,r-1,j-1))
            if r >= 2:
                add((1,r-1,j-1),(-1,r-2,j-1),(-1,r,j),(1,r-1,j))
            if j >= 2:
                add((1,r-1,j-1),(-1,r-1,j-2),(-1,r,j),(1,r,j-1))
    return keys,rh

@cache
def constants(n,h):
    a,b,c = (tuple(accumulate(p+(0,)*(n-len(p)),initial=0)) for p in h)
    assert a[-1]+b[-1] == c[-1]
    def edge(r,j):
        if j == 0: return a[r]
        if r == j: return c[r]
        assert r == n
        return a[n]+b[j]
    return tuple(sum(sign*edge(r,j) for sign,r,j in e)
                 for _,e in layout(n)[1])

@cache
def expr(terms):
    return "0" + "".join(("+" if k>0 else "-") +
                         (str(abs(k))+"*" if abs(k)!=1 else "") + "x"+str(i)
                         for i,k in terms)

def poly(n, offsets, active=None):
    keys,rh = layout(n)
    bounds = {}
    for z,((terms,_),v) in enumerate(zip(rh,offsets)):
        if active is not None and not active[z]: continue
        if not terms and v >= 0: continue
        bounds[terms] = min(bounds.get(terms,v),v)
    cond = " and ".join(expr(a)+">="+str(-v) for a,v in bounds.items())
    text = "{ ["+",".join("x"+str(i) for i in range(len(keys)))+"]"
    text += (" : "+cond if cond else "")+" }"
    p = read(ctx,text.encode())
    if not p: raise RuntimeError(text)
    p = detect(p)
    if not p: raise RuntimeError("equality detection failed")
    return p

@cache
def direction(n,u):
    d = constants(n,u)
    pt = sample(poly(n,d))
    if not pt: raise RuntimeError("missing direction witness")
    x = []
    for i in range(len(layout(n)[0])):
        v = coord(pt,3,i)
        if not v: raise RuntimeError("missing coordinate")
        x.append(num(v))
        vfree(v)
    pfree(pt)
    slack = tuple(v+sum(k*x[i] for i,k in terms)
                  for v,(terms,_) in zip(d,layout(n)[1]))
    assert min(slack) >= 0
    return slack

def contained(p,q):
    ans = subset(p,q)
    if ans not in (0,1): raise RuntimeError("exact subset test failed")
    return bool(ans)

def first_extra(n,b,u):
    # After subtracting t times the direction hive, the constraints are
    # L_i(x)+d_i+t*s_i >= 0. Their union over integer t>=0 is exactly
    # the system retaining only s_i=0, since all s_i are nonnegative.
    d, s = constants(n,b), direction(n,u)
    p0 = poly(n,d)
    def inside(p):
        try: return contained(p,p0)
        finally: sfree(p)
    def unchanged(t):
        return inside(poly(n,tuple(a+t*v for a,v in zip(d,s))))
    try:
        if inside(poly(n,d,tuple(v==0 for v in s))):
            return "inf"
        lo,hi = 0,1
        while unchanged(hi):
            lo,hi = hi,2*hi
        while hi-lo>1:
            mid=(hi+lo)//2
            if unchanged(mid): lo=mid
            else: hi=mid
        return hi
    finally:
        sfree(p0)
'''
(work/"rayisl.py").write_text(src)
ns = {}
exec(src,ns)
data = json.loads((work/"pilot.json").read_text())
S,U = [[ns["tup"](x) for x in data[k]] for k in ("S","U")]
assert set(data["base2"]) == {6}
# Each seed has exactly 3 and 6 hives, respectively, so the first
# extra integral point is exactly the requested fourth or seventh.
out = []
stats = Counter()
start = time.monotonic()
ordered = sorted(data["pilot"], key=lambda p:(p[2] is not None,p[0],p[1]))
for i,j,A,B in ordered:
    if A is None or B is None:
        b,u = S[i],U[j]
        if A is None: A = ns["first_extra"](5,b,u)
        if B is None: B = ns["first_extra"](10,ns["repeat"](b,2),ns["repeat"](u,2))
        assert A=="inf" or A>2
        assert B=="inf" or B>2
    out.append((i,j,A,B))
    stats[A,B] += 1
    if B!="inf" and (A=="inf" or B<A):
        print("candidate",S[i],U[j],A,B,flush=True)
        break
    if len(out)%100==0:
        print("rays",len(out),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>225: break
(work/"resolved.json").write_text(json.dumps(out))
print("exact thresholds:", sorted(stats.items(), key=str))
print("completed",len(out),"of",len(ordered),"elapsed",round(time.monotonic()-start,2))
```
