```python
import time, shutil
from functools import cache
import numpy as np

start = time.monotonic()
n = 15
cases = [(d,s) for d in range(2,8) for s in range(n)
         if s <= (1-s-d)%n and not (d == 2 and s in (0,14))]
assert len(cases) == 47
mask = (1 << 45)-1
wrap = sum(1 << (15*k+14) for k in range(6))
def bit(i,j):
    i,j = sorted((i%n,j%n))
    d = j-i
    if d>7:
        i,d = j,15-d
    return 0 if d<2 else 1 << (15*(d-2)+i)
def rot(t):
    return ((t & ~wrap)<<1) | ((t & wrap)>>14)
@cache
def tri(i,j):
    if j-i<=1:
        return (0,)
    return tuple(x|y|b for k in range(i+1,j)
                 for b in (bit(i,k)|bit(k,j),)
                 for x in tri(i,k) for y in tri(k,j))
ts = tri(0,14)
tri.cache_clear()
ea,eb = bit(14,1),bit(0,2)
aa = [x for x in ts if x&ea]
bb = [rot(x) for x in aa]
assert len(ts)==742900 and len(aa)==208012 and all(not(a&b) for a,b in zip(aa,bb))
assert set(bb)=={x for x in ts if x&eb}
def split(seq):
    return (np.fromiter((x&mask for x in seq),np.uint64,len(seq)),
            np.fromiter((x>>45 for x in seq),np.uint64,len(seq)))
t0,t1 = split(ts)
a0,a1 = split(aa)
b0,b1 = split(bb)
u0,u1 = a0|b0,a1|b1
del ts,aa,bb
def allows(lo,hi,c):
    return ((lo & np.uint64(c&mask)) | (hi & np.uint64(c>>45))) == 0
def faces(lo,hi,cyclic):
    F = {(i,1): np.ones(len(lo),np.uint32) for i in
         (range(15) if cyclic else range(1,14))}
    for h in range(2,14):
        for i in (range(15) if cyclic else range(1,15-h)):
            a = np.zeros(len(lo),np.uint32)
            for k in range(1,h):
                a += F[i,k]*F[(i+k)%15,h-k]
            c = bit(i,i+h)
            F[i,h] = a*allows(lo,hi,c if cyclic else c|rot(c))
    return F
L = np.empty(len(t0),np.uint32)
for i in range(0,len(L),8192):
    sl = slice(i,i+8192)
    L[sl] = faces(t0[sl],t1[sl],False)[1,13]
R = np.empty((len(cases),len(u0)),np.uint32)
for i in range(0,len(u0),8192):
    sl = slice(i,i+8192)
    F = faces(u0[sl],u1[sl],True)
    for k,(d,s) in enumerate(cases):
        R[k,sl] = F[s,d]*F[(s+d)%15,15-d]
del F

# Also compute |A_Q| and |B_Q| exactly: avoiding a star member
# and both specified ears must leave zero fillings containing c.
hits = np.zeros((2,len(cases)),np.int64)
for side,(v0,v1) in enumerate(((a0,a1),(b0,b1))):
    for i in range(0,len(v0),8192):
        sl = slice(i,i+8192)
        F = faces(v0[sl] | np.uint64(ea|eb),v1[sl],True)
        for k,(d,s) in enumerate(cases):
            hits[side,k] += np.count_nonzero((F[s,d]*F[(s+d)%15,15-d])==0)
outside = allows(t0,t1,ea|eb)
print("Columns: (s,d), |Q|, edges, isolated Q/eligible bins, positive min degrees L/R,"
      " |A_Q|/|B_Q|, |Q|+|A_Q|+|B_Q|",flush=True)
for k,(d,s) in enumerate(cases):
    c = bit(s,s+d)
    q = outside & ~allows(t0,t1,c)
    r = allows(u0,u1,c)
    dl,dr = L[q],R[k,r]
    edges = int(dl.sum(dtype=np.uint64))
    assert edges == int(R[k].sum(dtype=np.uint64)) == int(dr.sum(dtype=np.uint64))
    h = tuple(map(int,hits[:,k]))
    print((s,d),len(dl),edges,(int((dl==0).sum()),int((dr==0).sum())),
          (int(dl[dl>0].min()) if np.any(dl) else None,
           int(dr[dr>0].min()) if np.any(dr) else None),h,len(dl)+sum(h),flush=True)
print("Seconds",round(time.monotonic()-start,1),"compiler",shutil.which("c++"),flush=True)
```
