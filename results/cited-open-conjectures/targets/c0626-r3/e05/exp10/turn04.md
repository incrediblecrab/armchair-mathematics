```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np

# Masks encode XOR sumsets in F_2^4, with bit 0 denoting the identity.
shift = []
for v in range(16):
    t = [0]*65536
    for s in range(1,65536):
        b = s & -s
        t[s] = t[s ^ b] | (1 << ((b.bit_length()-1) ^ v))
    shift.append(t)

@lru_cache(maxsize=131072)
def plus(a,b):
    if a.bit_count() > b.bit_count():
        a,b = b,a
    s = 0
    while a and s != 65535:
        v = a & -a
        s |= shift[v.bit_length()-1][b]
        a ^= v
    return s

def add(f,v):
    return (1,) + tuple(b | shift[v][a] for a,b in zip(f,f[1:]+(0,)))

def get_min(m,js):
    keys = set()
    for r in range(5):
        f = (1,)
        for v in (0,)+tuple(1<<i for i in range(r)):
            f = add(f,v)
        def walk(f, lo):
            if len(f) == m+1:
                keys.add(tuple(f[j] for j in js))
                return
            for v in range(lo,1<<r):
                walk(add(f,v),v)
        walk(f,0)
    out = []
    for k in sorted(keys,key=lambda x:(sum(t.bit_count() for t in x),x)):
        if not any(all((v & w)==v for v,w in zip(h,k)) for h in out):
            out.append(k)
    return out

group = [(0,)]
for _ in range(4):
    group = [a + tuple(t^v for t in a) for a in group for v in range(1,16) if v not in a]
group = np.array(group,np.uint16)
assert group.shape == (20160,16)
powers = np.left_shift(np.uint16(1),group)
@lru_cache(maxsize=400)
def images(mask):
    return np.bitwise_or.reduce(powers[:,[v for v in range(16) if mask>>v&1]],axis=1)
def orbit(k):
    return np.column_stack([images(v) for v in k])

def catalogue(m,js):
    reps,allrows = [], np.empty((0,len(js)),np.uint16)
    for k in get_min(m,js):
        if len(allrows) and np.any(np.all((allrows & k)==allrows,axis=1)):
            continue
        rows = np.unique(orbit(k),axis=0)
        reps.append(k)
        allrows = np.concatenate((allrows,rows))
    print("m",m,"lengths",js,"orbit-minimal reps",reps,
          "oriented rows",len(allrows),flush=True)
    return reps,allrows

A, AV = catalogue(11,(4,6,8,10))
B, BV = catalogue(8,(2,4,6,8))
D, DV = catalogue(7,(2,4,6))
assert all(a[0]&a[1]&1 for a in A)
dv = [np.ascontiguousarray(v) for v in DV.T]
av = [np.ascontiguousarray(v) for v in AV.T]
stats = Counter()
misses = []
for b in B:
    b2,b4,b6,b8 = b
    stabilizer = np.flatnonzero(np.all(orbit(b)==b,axis=1))
    for c0 in B:
        CI = np.unique(orbit(c0),axis=0)
        remaining = set(map(tuple, CI[(CI[:,2] & b6)==0].tolist()))
        while remaining:
            c = remaining.pop()
            if len(stabilizer)>1:
                eq = np.column_stack([images(v)[stabilizer] for v in c])
                remaining.difference_update(map(tuple,eq.tolist()))
            c2,c4,c6,c8 = c
            stats["B,C orbits with disjoint six-layers"] += 1
            q66 = plus(b6,c6)
            q28 = plus(b2,c8) | plus(b8,c2)
            # A4 and A6 contain 0, and the pattern (0,6,6,6) needs no A.
            mask = ((dv[2] & (b6|c6|q66))==0) & ((dv[1] & q28)==0)
            for d2,d4,d6 in DV[mask].tolist():
                stats["D rows after A-independent cuts"] += 1
                ban6 = q66 | plus(b6,d6) | plus(c6,d6)
                ban4 = plus(q28,d4)
                ban8 = plus(plus(b4,c4),d2)
                ban10 = plus(plus(b2,c2),d4)
                ok = ((av[1]&ban6)==0) & ((av[0]&ban4)==0) & ((av[2]&ban8)==0) & ((av[3]&ban10)==0)
                if ok.any():
                    stats["unresolved oriented A rows"] += int(ok.sum())
                    if len(misses)<4:
                        misses.append((AV[ok][0].tolist(),b,c,(d2,d4,d6)))
print("scan:",dict(stats),"examples unresolved by all eight even patterns:",misses,flush=True)
```
