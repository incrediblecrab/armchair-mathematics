```python
from math import isqrt
from collections import defaultdict
from itertools import groupby
from time import monotonic
import numpy as np

n = 8277
known = {k for a,b in [(0,1516),(2069,2070),(3389,4888),(6207,6208),(6761,8277)]
         for k in range(a,b+1)}
parents = [frozenset()]
W = [1]
for k in range(n):
    W.append(-W[-1]*(n-k)//(k+1))
assert W[n] == -1
U = np.uint64
unit = sum(1 << (16*j) for j in range(4))
high = U(unit << 15)
odd = U((65535 << 16) | (65535 << 48))

def pack(v):
    return sum(int(x) << (16*j) for j,x in enumerate(v))

def col(q,k):
    return tuple((W[k]%q)*pow(n-2*k,t,q)%q for t in range(4))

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

def slices(cols,q):
    t = len(cols)//2
    x,y = table(cols[:t],q),table(cols[t:],q)
    xr = (x & U(65535)).astype(np.int32)
    yr = (y & U(65535)).astype(np.int32)
    perm = np.argsort(yr).astype(np.int32)
    off = np.searchsorted(yr[perm],np.arange(q+1)).astype(np.int32)
    xi = np.arange(len(x),dtype=np.int32)
    for residue in range(q):
        re = (residue-xr)%q
        lo = off[re]
        cnt = off[re+1]-lo
        end = np.cumsum(cnt,dtype=np.int32)
        i = np.repeat(xi,cnt)
        j = perm[np.arange(int(end[-1]),dtype=np.int32)+(lo-end+cnt)[i]]
        yield add(x[i],y[j],q), i.astype(np.int64) | (j.astype(np.int64)<<t)

def matches(sx,z):
    by = np.argsort(z)
    z = z[by]
    pos = np.searchsorted(sx,z)
    hits = np.flatnonzero((pos<len(sx)) & (sx[np.minimum(pos,len(sx)-1)]==z))
    for j in hits:
        for i in range(pos[j],np.searchsorted(sx,z[j],side="right")):
            yield i,int(by[j])

def reflected(q,keys):
    low = [k for k in keys if 2*k<n]
    rev = [n-k for k in low]
    assert set(low+rev)==set(keys)
    out,seen = [],0
    for x,idx in slices([pack(col(q,k)) for k in low],q):
        seen += len(x)
        if not len(x):
            continue
        target = (x & ~odd) | (neg(x,q) & odd)
        order = np.argsort(x)
        sx = x[order]
        for i,j in matches(sx,target):
            l,r = int(idx[order[i]]),int(idx[j])
            out.append(frozenset([k for h,k in enumerate(low) if (l>>h)&1]
                                +[k for h,k in enumerate(rev) if (r>>h)&1]))
    assert seen == 1 << len(low)
    return out

def extend(q,dom,keys,parents):
    d = len(keys)
    grouped = defaultdict(list)
    for s in parents:
        fixed = [col(q,k) for k in s&dom]
        grouped[pack(tuple(-sum(v[j] for v in fixed)%q for j in range(4)))].append(s)
    m = min(23,d,(d+(len(grouped)-1).bit_length())//2)
    x = table([pack(col(q,k)) for k in keys[:m]],q)
    order = np.argsort(x).astype(np.int32)
    sx = x[order]
    del x
    right = table([pack(tuple(-v%q for v in col(q,k))) for k in keys[m:]],q)
    out = []
    for target,group in grouped.items():
        for base in range(0,len(right),65536):
            z = add(right[base:base+65536],U(target),q)
            for i,j in matches(sx,z):
                mask = int(order[i]) | ((base+j)<<m)
                child = frozenset(k for h,k in enumerate(keys) if (mask>>h)&1)
                out.extend(s|child for s in group)
    return out

def runs(ks):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(sorted(ks)),lambda z:z[1]-z[0])
            for v in [[k for _,k in g]]]

primes = [q for a in (1,2) for q in range((8274-1750+a-1)//a,8274//a+1)
          if all(q%i for i in range(2,isqrt(q)+1))]
domains = {}
for q in primes:
    a,h = divmod(n,q)
    domains[q] = {b*q+j for b in range(a+1) for j in range(h+1)}

start = monotonic()
used,steps = set(),[]
while monotonic()-start < 230:
    active = set().union(*parents)
    ready = sorted((len(dom-known),-q) for q,dom in domains.items()
                   if q not in used and (dom-known or dom&active))
    if not ready:
        break
    d,mq = ready[0]
    q,dom = -mq,domains[-mq]
    keys = sorted(dom-known)
    if d>60 or (d>46 and (active or monotonic()-start>110)):
        print("next (fresh,prime):",[(x,-y) for x,y in ready[:8]])
        break
    assert dom == {k for k in range(n+1) if W[k]%q}
    if d>46:
        assert parents==[frozenset()]
        parents = reflected(q,keys)
    else:
        parents = extend(q,dom,keys,parents)
    assert frozenset() in parents
    assert all(all(sum(col(q,k)[j] for k in s&dom)%q==0 for j in range(4)) for s in parents)
    known.update(keys)
    used.add(q)
    steps.append((q,d,len(parents)))
    if d>=40 or len(parents)>1 or len(steps)%20==0:
        print("step (prime,fresh,models)",steps[-1],"seconds",round(monotonic()-start,1),flush=True)
    if len(parents)==1 and set(range(3299,n-3299+1)) <= known:
        break

print("steps",steps)
print("certified zero",runs(known-set().union(*parents)))
print("known domain",runs(known))
if len(parents)<=50:
    print("supports on known domain",[sorted(s) for s in parents])
```
