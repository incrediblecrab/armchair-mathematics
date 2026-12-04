```python
import numpy as np
from itertools import product
from collections import Counter
from math import lcm

m,h,n = 7,5,35
B = [(0,0),(0,1),(1,0),(1,2)]
U = np.uint64((1<<n)-1)
T = [{((x+a)%m,(y+b)%h) for a,b in B} for y in range(h) for x in range(m)]
pinned = T[0] | T[m]
k,w = np.array([U]), np.ones(1,dtype=np.int64)
for x,y in product(range(m),range(h)):
    if (x,y) in pinned:
        continue
    c = np.uint64(sum(1<<i for i,t in enumerate(T) if (x,y) in t))
    z = np.concatenate((k,k & (U^c)))
    order = np.argsort(z,kind="stable")
    z = z[order]
    start = np.r_[0,np.flatnonzero(z[1:] != z[:-1])+1]
    k,w = z[start],np.add.reduceat(np.tile(w,2)[order],start)
del z,order,start

def vr(a,d):
    return ((a << np.uint64(m*d)) & U) | (a >> np.uint64(n-m*d))

ok = (k & vr(k,2)) != 0
k,w = k[ok],w[ok]
lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def pop(a):
    if hasattr(np,"bitwise_count"):
        return np.bitwise_count(a)
    return lut[np.ascontiguousarray(a).view(np.uint8).reshape(-1,8)].sum(1,dtype=np.uint8)

# Decondition the pinned pair using integer masses. For each number of
# anchors invert separately rather than rounding any per-state mass.
# The many-anchor tail is tiny; use fixed-point integers for binning,
# checking exact recovery via residual bins if needed.
a = pop(k & vr(k,1))
scl = lcm(*map(int,np.unique(a)))
print("anchor denominator",scl,flush=True)
# Instead use a separate axis for anchors in each aggregate.
cl = np.zeros((8,128),dtype=np.int8)
for g in range(8):
    for s in range(1,128):
        b = s & -s
        i = b.bit_length()-1
        nbr = sum(1<<j for j in range(7) if i!=j and
                  (g >> (min((i-j)%7,(j-i)%7)-1))&1)
        cl[g,s] = max(cl[g,s^b],1+cl[g,s&nbr])
# Exact oriented profile tables for fixed pivot column(s), ignoring
# relative vertical alignment only after doing all five phase tests.
# Index by minimum horizontal support, witness count and projection.
hist = np.zeros((8,36,36,2),dtype=np.int64)
prof = np.zeros((4,8,36,36,1024),dtype=np.int64)
for i in range(0,len(k),60000):
    z,v,an = k[i:i+60000],w[i:i+60000],a[i:i+60000]
    r = pop(z).astype(np.intp)
    cols = [sum((((z >> np.uint64(x+7*y)) & np.uint64(1)) << np.uint64(y))
                for y in range(5)).astype(np.intp) for x in range(7)]
    s = np.sum([c!=0 for c in cols],axis=0,dtype=np.intp)
    g = np.zeros(len(z),dtype=np.intp)
    phases = [z]+[vr(z,d) for d in range(1,5)]
    for d in range(1,4):
        lo = np.uint64(sum(((1<<(7-d))-1)<<(j*7) for j in range(5)))
        moved = ((z&lo) << np.uint64(d)) | ((z&(U^lo)) >> np.uint64(7-d))
        g |= np.logical_and.reduce([(moved & q)!=0 for q in phases]).astype(np.intp) << (d-1)
    np.add.at(hist[:,:,:,0],(s,r,an),v)
    np.add.at(hist[:,:,:,1],(s,r,an),v*cl[g,127])
    for d in range(4):
        for x in range(7):
            p = cols[x]+(32*cols[(x+d)%7] if d else 0)
            np.add.at(prof[d],(s,r,an,p),v)
del k,w,a
from fractions import Fraction
def decond(ar,mult):
    out = np.zeros(ar.shape[:2]+ar.shape[3:],dtype=np.int64)
    # After grouping by support size and witness count the incidence
    # table is translation-invariant only up to the phase of a projection.
    # Canonicalize the simultaneous vertical phase before division.
    for j in range(1,36):
        v = ar[:,:,j]*mult
        assert np.all(v % j == 0)
        out += v//j
    return out
N = decond(hist[:,:,:,0],35)
cap = decond(hist[:,:,:,1],5)
print("support, eligible mass, horizontal cap, cap for support >= s",
      [(s,int(N[s].sum()),int(cap[s].sum()),int(cap[s:].sum())) for s in range(1,8)],flush=True)

def rot(p):
    return ((p<<1)&31)|(p>>4)
def rot2(p):
    return rot(p&31)+32*rot(p>>5)
def orbit(p):
    o = [p]
    for _ in range(4):
        o.append(rot2(o[-1]))
    return o
canon = np.array([min(orbit(p)) for p in range(1024)])
reps = np.unique(canon)
sparse = np.zeros((4,8,36,len(reps)),dtype=np.int64)
for d in range(4):
    grouped = np.zeros((8,36,36,len(reps)),dtype=np.int64)
    for p in range(1024):
        grouped[:,:,:,np.searchsorted(reps,canon[p])] += prof[d,:,:,:,p]
    sparse[d] = decond(grouped,5)
del prof,grouped
A = 369098752
for d in range(4):
    aff = [(x,y) for x,y in product(range(7),range(5)) if x in {0,d,(d+1)%7,1}]
    # A proposed pivot is realizable iff the union of its actual witnesses
    # has exactly that signature; this also checks for forced third columns.
    def realizable(p):
        fixed = set()
        for x in {0,d}:
            col = (p >> (5 if x else 0)) & 31
            for y in range(5):
                if col & (1<<y):
                    fixed.update(T[x+7*y])
        return all((t <= fixed) == bool((p >> ((5 if i%7 else 0)+i//7))&1)
                   if i%7 in {0,d} else not (t<=fixed) for i,t in enumerate(T))
    pivots = []
    for p in reps:
        p = int(p)
        if not (p&31) or bool(p>>5)!=bool(d):
            continue
        if not all(p&q for q in orbit(p)) or not realizable(p):
            continue
        meet = np.logical_and.reduce([(reps&q)!=0 for q in orbit(p)])
        z = sparse[d][:,:,meet].sum(axis=-1)
        pivots.append((p,int(z[1+bool(d):].sum()),int(z[:,p.bit_count():].sum())))
    print("distance",d,"realizable pivots",len(pivots),
          "exceeding majority using minimum support",sum(u>A for _,u,_ in pivots),
          "using minimum witness count",sum(v>A for _,_,v in pivots),
          "min-support examples",sorted(pivots,key=lambda t:-t[1])[:6],flush=True)
```
