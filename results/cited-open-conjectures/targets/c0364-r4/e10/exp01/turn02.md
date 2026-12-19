```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import ceil, floor
from fractions import Fraction

n = 8
G = {(i,j) for i in range(n+1) for j in range(n+1-i)}
I = sorted((i,j) for i,j in G if i*j and i+j<n)
J = {p:t for t,p in enumerate(I)}
R = []
for p,q in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for i,j in sorted(G):
        a,b,c = (i+p[0],j+p[1]),(i+q[0],j+q[1]),(i+p[0]+q[0],j+p[1]+q[1])
        if {a,b,c} <= G:
            R.append({(i,j):-1,c:-1,a:1,b:1})
cols = [tuple(r.get(v,0) for r in R) for v in I]
sym = [tuple(J[tuple((i,j,n-i-j)[t] for t in s[:2])] for i,j in I)
       for s in permutations(range(3))]
# A record opens one edge: put its endpoints first. Coordinates at each
# varying site are the three binary vertex values, encoded by bits 0,1,2.
swap = {z: ((z&1)<<1) | ((z&2)>>1) | (z&4) for z in range(1,7)}
def canonical(sites,zs):
    return min(tuple(sorted((f[i],z) for i,z in zip(sites,v)))
               for f in sym for v in (zs,tuple(swap[z] for z in zs)))

@lru_cache(None)
def planar(norms):
    # Relax just enough integer slack to cross the edge [0,U] (b<0).
    # All rows supporting that edge have h=0, k>0 and minimum slack 0.
    H = [(h,k,max(0,-h,-k)+int(h==0 and k>0)) for h,k in norms if h or k]
    pts = []
    for (h,k,s),(l,m,t) in combinations(H,2):
        d = h*m-k*l
        if d == 0: continue
        a,b = k*t-m*s,l*s-h*t
        if d < 0: d,a,b = -d,-a,-b
        if all(x*a+y*b+v*d>=0 for x,y,v in H):
            pts.append((Fraction(a,d),Fraction(b,d)))
    assert pts and min(b for a,b in pts)<0
    for a in range(ceil(min(p[0] for p in pts)),floor(max(p[0] for p in pts))+1):
        for b in range(ceil(min(p[1] for p in pts)),floor(max(p[1] for p in pts))+1):
            if (a,b) not in ((0,0),(1,0),(0,1)) and all(h*a+k*b+s>=0 for h,k,s in H):
                return None
    return min(pts,key=lambda p:(p[1],p[0]))

def records(size):
    for sites in combinations(range(len(I)),size):
        if tuple(sorted(sites)) != min(tuple(sorted(f[i] for i in sites)) for f in sym): continue
        sub = [tuple(cols[j][t] for j in sites) for t in range(len(R))]
        sub = set(sub)
        seen = set()
        for zs in product(range(1,7),repeat=size):
            u = tuple(((z>>1)&1)-(z&1) for z in zs)
            v = tuple(((z>>2)&1)-(z&1) for z in zs)
            if not any(u[i]*v[j]!=u[j]*v[i] for i,j in combinations(range(size),2)): continue
            key = canonical(sites,zs)
            if key in seen: continue
            seen.add(key)
            assert tuple(i for i,z in key)==sites
            norms = tuple(sorted({(sum(c*t for c,t in zip(r,u)),sum(c*t for c,t in zip(r,v))) for r in sub}))
            if planar(norms) is not None:
                yield key

# Check whether a full, 21-dimensional fourth *integral* offset is already
# forced at the minimum edge-opening slacks. Use exact QF_LIA through libz3.
import ctypes as C
from ctypes.util import find_library
L = C.CDLL(find_library("z3"))
def bind(name, res, *args):
    f = getattr(L,"Z3_"+name); f.restype=res; f.argtypes=list(args); return f
ptr,st = C.c_void_p,C.c_char_p
cfg = bind("mk_config",ptr)()
mk = bind("mk_context",ptr,ptr)
drop = bind("del_context",None,ptr)
ev = bind("eval_smtlib2_string",st,ptr,st)
def solve(txt):
    c = mk(cfg)
    try: return ev(c,txt.encode()).decode().strip()
    finally: drop(c)
def expr(items):
    terms = [v if a==1 else "(- %s)"%v if a==-1 else "(* %d %s)"%(a,v)
             for a,v in items if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ %s)"%" ".join(terms)
W = ["w%d"%j for j in range(21)]
WX = [expr((r.get(p,0),w) for p,w in zip(I,W)) for r in R]
prefix = "(set-logic QF_LIA)\n"+"".join("(declare-const %s Int)\n"%w for w in W)
def full_check(key):
    u,v = [0]*21,[0]*21
    for i,z in key: u[i],v[i] = ((z>>1)&1)-(z&1),((z>>2)&1)-(z&1)
    h = [sum(r.get(p,0)*x for p,x in zip(I,u)) for r in R]
    k = [sum(r.get(p,0)*x for p,x in zip(I,v)) for r in R]
    S = [max(0,-a,-b)+int(a==0 and b>0) for a,b in zip(h,k)]
    txt = prefix + "".join("(assert (>= %s %d))\n"%(e,-s) for e,s in zip(WX,S))
    for x in ([0]*21,u,v):
        txt += "(assert (not (and %s)))\n"%" ".join("(= %s %d)"%(w,i) for w,i in zip(W,x))
    return solve(txt+"(check-sat)")

from time import monotonic
start = monotonic()
kept,counts = [],Counter()
for size in (2,3,4):
    for rec in records(size):
        if monotonic()-start>235: break
        status = full_check(rec)
        counts[size,status] += 1
        if status=="unsat":
            kept.append(rec)
            if len(kept)==64: break
        elif status!="sat": raise RuntimeError(status)
    if len(kept)==64 or monotonic()-start>235: break
print("Minimum edge-opening projection, by support size and full fourth-offset feasibility:",dict(counts))
print("Reconstructed formal records with rational excess and exactly 3 full integer offsets:",len(kept))
print("Site order:",I)
print("Records as (site index, three-bit vertex pattern), low two bits on the opened edge:")
print(kept)
print("These are reconstructed records, not identified with unprovided historical IDs; no actual anchor is certified yet.")
```
