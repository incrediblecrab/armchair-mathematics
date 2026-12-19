```python
from math import comb, isqrt
from itertools import groupby
from time import monotonic
import numpy as np

n, N = 8277, 8274
zero = {k for a,b in [(0,284),(2069,2070),(4001,4276),(6207,6208),(7993,8277)]
        for k in range(a,b+1)}
U = np.uint64
unit = sum(1 << (16*t) for t in range(4))
high = U(unit << 15)
def pack(v):
    return sum(int(x) << (16*t) for t,x in enumerate(v))
def add(x,y,q):
    s = x+y
    return s-(((s+U(unit*(32768-q))) & high) >> U(15))*U(q)
def table(cols,q):
    v = np.empty(1 << len(cols),dtype=np.uint64)
    v[0] = 0
    for i,c in enumerate(cols):
        m = 1 << i
        for j in range(0,m,65536):
            h = min(m,j+65536)
            v[m+j:m+h] = add(v[j:h],U(c),q)
    return v
def vecs(q,keys):
    a,r = divmod(N,q)
    c = [1]
    for j in range(1,r+1):
        c.append(-c[-1]*(r+1-j)*pow(j,-1,q)%q)
    out = []
    for k in keys:
        b,j = divmod(k,q)
        w = (-1)**b*comb(a,b)
        out.append(tuple(w*c[j-t]%q if 0<=j-t<=r else 0 for t in range(4)))
    return out
def neg(v,q):
    return tuple(-x%q for x in v)

# Enumerate a 27-bit half-table in slices of one congruence, rather
# than storing it. Each slice retains the original assignment masks.
def sliced(cols,q):
    t = len(cols)//2
    x,y = table(cols[:t],q),table(cols[t:],q)
    xr = (x & U(65535)).astype(np.int32)
    yr = (y & U(65535)).astype(np.int32)
    perm = np.argsort(yr)
    off = np.searchsorted(yr[perm],np.arange(q+1)).astype(np.int32)
    def get(bucket):
        re = (bucket-xr)%q
        lo = off[re]
        counts = off[re+1]-lo
        end = np.cumsum(counts,dtype=np.int32)
        i = np.repeat(np.arange(len(x),dtype=np.int32),counts)
        j = perm[np.arange(int(end[-1]),dtype=np.int32) + (lo-end+counts)[i]]
        return add(x[i],y[j],q), i.astype(np.int64) | (j.astype(np.int64)<<t)
    return get
def hard(q,keys):
    vs = vecs(q,keys)
    m = len(keys)//2
    A = sliced([pack(v) for v in vs[:m]],q)
    B = sliced([pack(neg(v,q)) for v in vs[m:]],q)
    ans = []
    for residue in range(q):
        x,ix = A(residue)
        y,iy = B(residue)
        order = np.argsort(x)
        sx = x[order]
        pos = np.searchsorted(sx,y)
        ok = np.flatnonzero((pos<len(x)) & (sx[np.minimum(pos,len(x)-1)]==y)) if len(x) else []
        for j in ok:
            for i in order[pos[j]:np.searchsorted(sx,y[j],side="right")]:
                ans.append(int(ix[i]) | (int(iy[j])<<m))
    return ans

def bands(q):
    a = N//q
    h = n-a*q
    return [k for b in range(a+1) for k in range(b*q,b*q+h+1)]

start = monotonic()
q = 3989
keys = sorted(set(bands(q))-zero)
masks = hard(q,keys)
branches = [{k for i,k in enumerate(keys) if (s>>i)&1} for s in masks]
known = zero.union(keys)
print("3989 exact projected model count",len(branches),"on",len(keys),
      "fresh layers; seconds",round(monotonic()-start,1),flush=True)

primes = [q for a in (1,2) for q in range((N-1750+a-1)//a,N//a+1)
          if all(q%d for d in range(2,isqrt(q)+1))]
domains = {q:set(bands(q)) for q in primes}
used = {3989}
steps = []
while monotonic()-start < 230:
    ready = sorted((len(dom-known),-q) for q,dom in domains.items() if q not in used
                   and (dom-known or any(dom&s for s in branches)))
    if not ready:
        break
    d,mq = ready[0]
    q = -mq
    if d>44 or (1 << ((d+1)//2))*len(branches) > 30_000_000:
        print("next (fresh,prime):",[(x,-y) for x,y in ready[:8]])
        break
    dom = domains[q]
    keys = sorted(dom-known)
    fixed = sorted(dom & set.union(*branches))
    cols = vecs(q,keys+fixed)
    fixedcols = dict(zip(fixed,cols[d:]))
    m = d//2
    left = table([pack(v) for v in cols[:m]],q)
    perm = np.argsort(left)
    sx = left[perm]
    right = table([pack(neg(v,q)) for v in cols[m:d]],q)
    out = []
    for s in branches:
        target = pack(tuple(-sum(fixedcols[k][j] for k in s&dom)%q for j in range(4)))
        for b in range(0,len(right),65536):
            v = add(right[b:b+65536],U(target),q)
            pos = np.searchsorted(sx,v)
            hits = np.flatnonzero((pos<len(sx)) & (sx[np.minimum(pos,len(sx)-1)]==v))
            for j in hits:
                for i in perm[pos[j]:np.searchsorted(sx,v[j],side="right")]:
                    mask = int(i) | ((b+int(j)) << m)
                    out.append(s | {k for h,k in enumerate(keys) if (mask>>h)&1})
    branches = out
    known.update(keys)
    used.add(q)
    steps.append((q,d,len(out)))
    assert any(not s for s in out)
    if len(steps)%15==0 or len(out)>1:
        print("step (prime,fresh,models)",steps[-1],flush=True)

def runs(ks):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(sorted(ks)),lambda z:z[1]-z[0])
            for v in [[k for _,k in g]]]
print("steps",steps)
print("forced zero",runs(known-set.union(*branches)))
print("known domain",runs(known))
if len(branches)<=100:
    print("supports on known domain",[sorted(s) for s in branches])
```
