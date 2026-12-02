```python
from pathlib import Path
src = r'''
import itertools as it
import collections
import functools
import numpy as np
from experiment_h11_t4_6b25661c import shapes, ranges, interfaces

F = (1 << 14) - 1
pc = np.array([i.bit_count() for i in range(F + 1)], dtype=np.int16)
def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def partitions():
    ll, ss = [], []
    for i, j in it.combinations(range(14), 2):
        s = (1 << i) | (1 << j)
        free = F ^ s
        l = free
        while l:
            if 2 <= l.bit_count() <= 10:
                ll.append(l)
                ss.append(s)
            l = (l - 1) & free
    return np.asarray(ll, dtype=np.int32), np.asarray(ss, dtype=np.int32)
L, S = partitions()
R = F ^ L ^ S
A, B = L & 127, R >> 7
SX, SY = S & 127, S >> 7
MX = (A != 0) & (B != 0)
IX, IY = A + 128*SX, B + 128*SY
SIZE = pc[L]
cross = {(u,v): ((L & (1<<u)) != 0) & ((R & (1<<v)) != 0)
         for u in range(7,14) for v in range(7)}

@functools.lru_cache(maxsize=256)
def local(d):
    # Viewed from the low-outdegree side (reverse all arcs for Y).
    # d[j] is the exact internal indegree. P,S,T partition this side.
    # Return minimum number of interface arcs from P, upper bound on
    # interface arcs from outside P, and feasibility of saturating S from P.
    lower = np.full(16384, 99, dtype=np.int16)
    outside = np.full(16384, -1, dtype=np.int16)
    sat = np.zeros(16384, dtype=bool)
    for p in range(128):
        pp = bits(p)
        for q in range(128):
            if p&q or q.bit_count()>2:
                continue
            qq, tt = bits(q), bits(127 ^ p ^ q)
            a, w, t = len(pp), pp+qq, len(tt)
            dem = sorted((d[j] for j in tt), reverse=True)
            # All predecessors of T lie in T+S. Rows have capacity three
            # and the diagonal is forbidden. Test every column-subset size.
            if any(sum(dem[:i]) > (t+len(qq)-i)*min(3,i)+i*min(3,i-1)
                   for i in range(1,t+1)):
                continue
            need = max(0, 3-len(qq)) if a else 0
            ok = True
            for i in range(1,a+1):
                # Maximum row-subset deficit at cardinality i, correcting
                # precisely for diagonal holes before applying column caps.
                deficit = (3*i - sum(min(i,d[j]) for j in w)
                           + min(i,sum(d[j]>=i for j in pp)))
                need = max(need,deficit)
                if deficit > i+1:
                    ok = False  # four interface edges contain a three-matching
            if not ok or need > min(4,a+1):
                continue
            idx=p+128*q
            lower[idx]=need
            outside[idx]=3*(7-a)-sum(dem)
            sat[idx]=all(d[j]>0 for j in qq)
    return lower, outside, sat

def domains(H):
    rr=ranges(H)
    if not rr:
        return None
    dx=tuple(4-sum(v==j for u,v in H) for j in range(7))
    dy=tuple(4-sum(u==j for u,v in H) for j in range(7,14))
    lx,cx,tx=local(dx)
    ly,cy,ty=local(dy)
    x,y=lx[IX],ly[IY]
    valid=((x+y<=4) & (cx[IX]>=y) & (cy[IY]>=x)
           & (~MX | (tx[IX] & ty[IY] & (x<=7-pc[B]) & (y<=7-pc[A]))))
    n=np.zeros(len(L),dtype=np.uint8)
    for e in H:
        n+=cross[e]
    valid &= n==1
    return [np.flatnonzero(valid & cross[e] & (SIZE>=lo) & (SIZE<=hi)).astype(np.int32)
            for e,(lo,hi) in zip(H,rr)]

@functools.lru_cache(None)
def union_pairs(n):
    aa,bb=[],[]
    for a in range(1<<n):
        free=(1<<n)-1-a
        b=free
        while True:
            aa.append(a); bb.append(b)
            if not b: break
            b=(b-1)&free
    a,b=np.array(aa,dtype=np.int16),np.array(bb,dtype=np.int16)
    return a,b,a|b

def packing(H,ds):
    # Exact simultaneous disjoint-shore support at each heavy star.
    # Iterate until no witness is lost; retain its full partition identity.
    if ds is None or any(len(d)==0 for d in ds):
        return None
    ds=ds[:]
    groups=[]
    for w in range(14):
        ids=[i for i,e in enumerate(H) if w in e]
        if len(ids)<2: continue
        endpoint={z for i in ids for z in H[i]}
        free=sorted(set(range(14))-endpoint)
        n=len(free)
        proj=np.zeros(1<<14,dtype=np.int16)
        m=np.arange(1<<14,dtype=np.int32)
        for j,k in enumerate(free):
            proj |= (((m>>k)&1)<<j).astype(np.int16)
        groups.append((ids,L if w<7 else R,n,proj))
    while True:
        changed=False
        for ids,shore,n,proj in groups:
            allm=(1<<n)-1
            pm=[proj[shore[ds[i]]] for i in ids]
            supports=[]
            for z in pm:
                tab=np.zeros(1<<n,dtype=bool)
                tab[z]=True
                supports.append(tab)
            for j,i in enumerate(ids):
                rest=[v for k,v in enumerate(supports) if k!=j]
                can=rest[0].copy()
                for v in rest[1:]:
                    a,b,union=union_pairs(n)
                    out=np.zeros_like(can)
                    out[union[can[a]&v[b]]]=True
                    can=out
                # Upward closure: may leave some free vertices unused.
                for k in range(n):
                    h=1<<k
                    t=can.reshape(-1,2*h)
                    t[:,h:] |= t[:,:h]
                keep=can[allm^pm[j]]
                if not keep.any(): return None
                if not keep.all():
                    ds[i]=ds[i][keep]
                    changed=True
        if not changed: return ds

def branch(H,ds,pure=False):
    if ds is None: return None
    if pure: ds=[d[~MX[d]] for d in ds]
    out=packing(H,ds)
    if out is not None and not pure and not any(MX[d].any() for d in out):
        return None
    return out
'''
path=Path("experiment_h11_t4_marks_6b25661c.py")
if path.exists():
    assert path.read_text()==src
else:
    path.write_text(src)
exec(src)
import time, hashlib
start=time.monotonic()
stats=collections.Counter()
surv=collections.defaultdict(list)
digest=hashlib.sha256()
for i,(orders,H) in enumerate(shapes()):
    ds=domains(H)
    stats["shapes"]+=1
    if ds is None or not all(len(d) for d in ds):
        stats["unary failure"]+=1
        continue
    for name,pure in [("mixed",False),("pure",True)]:
        out=branch(H,ds,pure)
        if out is None: continue
        lengths=tuple(map(len,out))
        surv[name].append((sum(lengths),i,orders,min(lengths),max(lengths),
                           sum(int(MX[d].sum()) for d in out)))
        digest.update(repr((name,i,H)).encode())
        for d in out: digest.update(d.astype("<i4").tobytes()+b";")
print("seconds",round(time.monotonic()-start,2),"partitions",len(L),"initial",dict(stats))
for name in ("mixed","pure"):
    z=sorted(surv[name])
    print(name,"surviving shapes",len(z),"by orders",dict(collections.Counter(v[2] for v in z)))
    print("smallest domain totals (total,shape,orders,min,max,mixed marks):",z[:12])
    print("largest",z[-2:])
print("domain digest",digest.hexdigest())
```
