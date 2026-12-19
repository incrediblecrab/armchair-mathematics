```python
from math import comb, isqrt
from collections import defaultdict
from itertools import groupby
from time import monotonic
import numpy as np

n = 8277
known = {k for a,b in [(0,488),(2069,2070),(3907,4370),(6207,6208),(7789,8277)]
         for k in range(a,b+1)}
branches = [frozenset()]
U = np.uint64
unit = sum(1 << (16*j) for j in range(4))
high = U(unit << 15)
even = U(65535 | (65535 << 32))
odd = ~even

def pack(v):
    return sum(int(x) << (16*j) for j,x in enumerate(v))

def add(x,y,q):
    s = x+y
    return s-(((s+U(unit*(32768-q))) & high) >> U(15))*U(q)

def neg(x,q):
    return (((x+U(unit*32767)) & high) >> U(15))*U(q)-x

def table(cols,q):
    out = np.empty(1 << len(cols),dtype=np.uint64)
    out[0] = 0
    for j,c in enumerate(cols):
        m = 1 << j
        for i in range(0,m,65536):
            h = min(m,i+65536)
            out[m+i:m+h] = add(out[i:h],U(c),q)
    return out

def columns(q,ks):
    a,h = divmod(n,q)
    binom = [1]
    for j in range(1,h+1):
        binom.append(-binom[-1]*(h+1-j)*pow(j,-1,q)%q)
    out = []
    for k in ks:
        b,j = divmod(k,q)
        w = (-1)**b * comb(a,b) * binom[j]
        out.append(tuple(w*pow(n-2*k,t,q)%q for t in range(4)))
    return out

def sliced(cols,q):
    t = len(cols)//2
    x,y = table(cols[:t],q),table(cols[t:],q)
    xr = (x & U(65535)).astype(np.int32)
    yr = (y & U(65535)).astype(np.int32)
    perm = np.argsort(yr).astype(np.int32)
    off = np.searchsorted(yr[perm],np.arange(q+1)).astype(np.int32)
    xi = np.arange(len(x),dtype=np.int32)
    def get(bucket):
        re = (bucket-xr)%q
        lo = off[re]
        counts = off[re+1]-lo
        end = np.cumsum(counts,dtype=np.int32)
        i = np.repeat(xi,counts)
        j = perm[np.arange(int(end[-1]),dtype=np.int32)+(lo-end+counts)[i]]
        return add(x[i],y[j],q), i.astype(np.int64) | (j.astype(np.int64)<<t)
    return get

def slice_join(q,keys):
    low = [k for k in keys if 2*k<n]
    rev = [n-k for k in low]
    assert set(low+rev)==set(keys) and len(low+rev)==len(keys)
    vs = columns(q,low)
    assert columns(q,rev)==[tuple((-v[j] if j%2==0 else v[j])%q
                                   for j in range(4)) for v in vs]
    get = sliced([pack(v) for v in vs],q)
    out = []
    for b in range(q):
        x,idx = get(b)
        if not len(x):
            continue
        target = (x & even) | (neg(x,q) & odd)
        order = np.argsort(x)
        sx = x[order]
        pos = np.searchsorted(sx,target)
        hits = np.flatnonzero((pos<len(x)) & (sx[np.minimum(pos,len(x)-1)]==target))
        for j in hits:
            for i in order[pos[j]:np.searchsorted(sx,target[j],side="right")]:
                l,r = int(idx[i]),int(idx[j])
                out.append(frozenset([k for h,k in enumerate(low) if (l>>h)&1]
                                    +[k for h,k in enumerate(rev) if (r>>h)&1]))
    return out

def extend(q,dom,keys,branches):
    occupied = sorted(dom & set().union(*branches))
    d = len(keys)
    cols = columns(q,keys+occupied)
    fc = dict(zip(occupied,cols[d:]))
    grouped = defaultdict(list)
    for s in branches:
        fixed = s & dom
        v = tuple(-sum(fc[k][j] for k in fixed)%q for j in range(4))
        grouped[pack(v)].append(s)
    m = min(23,d,(d+(len(grouped)-1).bit_length())//2)
    x = table([pack(v) for v in cols[:m]],q)
    order = np.argsort(x).astype(np.int32)
    sx = x[order]
    del x
    right = table([pack(tuple(-v[j]%q for j in range(4))) for v in cols[m:d]],q)
    out = []
    for target,parents in grouped.items():
        for base in range(0,len(right),65536):
            z = add(right[base:base+65536],U(target),q)
            by = np.argsort(z)
            z = z[by]
            pos = np.searchsorted(sx,z)
            hits = np.flatnonzero((pos<len(sx)) & (sx[np.minimum(pos,len(sx)-1)]==z))
            for j in hits:
                for i in order[pos[j]:np.searchsorted(sx,z[j],side="right")]:
                    mask = int(i) | ((base+int(by[j]))<<m)
                    child = frozenset(k for h,k in enumerate(keys) if (mask>>h)&1)
                    out.extend(s | child for s in parents)
    return out

primes = [q for a in (1,2) for q in range((8274-1750+a-1)//a,8274//a+1)
          if all(q%i for i in range(2,isqrt(q)+1))]
domains = {}
for q in primes:
    a,h = divmod(n,q)
    domains[q] = {b*q+j for b in range(a+1) for j in range(h+1)}

start = monotonic()
used,steps = set(),[]
while monotonic()-start < 215:
    active = set().union(*branches)
    ready = sorted((len(dom-known),-q) for q,dom in domains.items()
                   if q not in used and (dom-known or dom&active))
    if not ready:
        break
    d,mq = ready[0]
    q,dom = -mq,domains[-mq]
    keys = sorted(dom-known)
    if d>58 or (d>46 and (active or monotonic()-start>147)):
        print("next (fresh,prime):",[(x,-y) for x,y in ready[:8]])
        break
    if d>46:
        assert branches==[frozenset()]
        branches = slice_join(q,keys)
    else:
        branches = extend(q,dom,keys,branches)
    known.update(keys)
    used.add(q)
    steps.append((q,d,len(branches)))
    assert frozenset() in branches
    if d>=40 or len(branches)>1 or len(steps)%15==0:
        print("step (prime,fresh,models)",steps[-1],"seconds",round(monotonic()-start,1),flush=True)

def runs(ks):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(sorted(ks)),lambda z:z[1]-z[0])
            for v in [[k for _,k in g]]]
print("steps",steps)
print("certified zero",runs(known-set().union(*branches)))
print("known domain",runs(known))
if len(branches)<=50:
    print("supports on known domain",[sorted(s) for s in branches])
```
