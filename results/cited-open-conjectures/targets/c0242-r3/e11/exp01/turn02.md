```python
from math import comb, isqrt, prod
from collections import defaultdict
from itertools import groupby
from time import monotonic
import numpy as np

n, d = 8279, 8276
def interval(a, b):
    return ((1 << (b-a+1))-1) << a

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

def ranges(m):
    return [(g[0],g[-1]) for _,it in groupby(enumerate(bits(m)),lambda z:z[1]-z[0])
            if (g := [k for _,k in it])]

# Forced zeros only, from turn 1; no symmetry assumption on the unknown bits.
U = sum(interval(a,b) for a,b in [(134,2068),(2073,4072),(4207,6206),(6211,8145)])
c = [1]
for j in range(d):
    c.append(-c[-1]*(d-j)//(j+1))

bands = {}
for p in range(isqrt(d)+1,d+1):
    if any(p%j==0 for j in range(2,isqrt(p)+1)):
        continue
    a,r = divmod(d,p)
    band = 0
    for i in range(a+1):
        band |= interval(i*p,i*p+r+3)
    bands[p] = band

# Combine proportional four-vectors, retaining, for EVERY achievable scalar,
# the union of the bits occupied by its realizations.
CAP = 1 << 23
def plan(p,m):
    groups = defaultdict(list)
    for k in bits(m):
        v = tuple(c[k-t]%p if 0<=k-t<=d else 0 for t in range(4))
        w = next((x for x in v if x),None)
        if w is None:
            continue
        inv = pow(w,-1,p)
        groups[tuple(x*inv%p for x in v)].append((k,w))
    domains = []
    cost = 1
    for v,items in groups.items():
        tab = {0:0}
        for k,w in items:
            old = list(tab.items())
            b = 1<<k
            for z,mask in old:
                y = (z+w)%p
                tab[y] = tab.get(y,0) | mask | b
        cost *= len(tab)
        if cost > CAP*CAP:
            return None
        domains.append((v,tab))
    sides = [[],[]]
    sizes = [1,1]
    for g in sorted(domains,key=lambda g:-len(g[1])):
        i = int(sizes[1]<sizes[0])
        sides[i].append(g)
        sizes[i] *= len(g[1])
    if max(sizes)>CAP:
        return None
    return (sum(sizes),sides)

# Four independent residues in 15-bit lanes. Each sum before reduction is <2p.
rep = sum(1<<(15*t) for t in range(4))
high = (1<<14)*rep
def keys(gs,p,sign):
    N = prod(len(tab) for _,tab in gs)
    a = np.empty(N,dtype=np.int64)
    a[0] = 0
    h = 1
    for v,tab in gs:
        for i,z in enumerate(tab):
            if i==0:
                assert z==0
                continue
            b = sum((sign*z*x%p)<<(15*t) for t,x in enumerate(v))
            x = a[:h]+b
            a[i*h:(i+1)*h] = x-p*(((x+((1<<14)-p)*rep)&high)>>14)
        h *= len(tab)
    return a

def hit_union(gs,idx):
    mask = 0
    for _,tab in gs:
        vals = list(tab.values())
        for z in np.unique(idx%len(vals)):
            mask |= vals[int(z)]
        idx = idx//len(vals)
    return mask

def join(p,sides,m):
    l,r = sides
    L,R = keys(l,p,1),keys(r,p,-1)
    A = np.sort(L)
    right_hits = []
    count = 0
    for i in range(0,len(R),1<<17):
        v = R[i:i+(1<<17)]
        lo = A.searchsorted(v,'left')
        hi = A.searchsorted(v,'right')
        count += int(np.sum(hi-lo))
        j = np.flatnonzero(hi!=lo)
        if len(j):
            right_hits.append(j+i)
    assert count>0
    del A
    ri = np.concatenate(right_hits)
    found = np.unique(R[ri])
    if len(found)==1:
        li = np.flatnonzero(L==found[0])
    else:
        li = np.flatnonzero(np.isin(L,found,kind='sort'))
    keep = hit_union(l,li)|hit_union(r,ri)
    # A zero coefficient in every equation puts no restriction on its bit.
    for k in bits(m):
        if all(not(0<=k-t<=d) or c[k-t]%p==0 for t in range(4)):
            keep |= 1<<k
    return keep,count

start = monotonic()
seen,cache = {},{}
record = []
while monotonic()-start<225:
    candidates = []
    for p,b in bands.items():
        m = b & U
        if not m or m==seen.get(p) or m.bit_count()>180:
            continue
        if p not in cache or cache[p][0]!=m:
            cache[p] = m,plan(p,m)
        candidate = cache[p][1]
        if candidate is not None:
            candidates.append((candidate[0],-p))
    if not candidates:
        break
    cost,negp = min(candidates)
    p = -negp
    m,(_,sides) = cache[p]
    seen[p] = m
    keep,count = join(p,sides,m)
    if keep!=m:
        U &= ~(m^keep)
        record.append((p,m.bit_count(),count,(m^keep).bit_count()))
    if len(record) and len(record)%100==0 and keep!=m:
        print("progress",len(record),U.bit_count(),round(monotonic()-start,1),flush=True)

print("productive joins (p, input bits, matching aggregate assignments, forced zeros):",record)
print("remaining",U.bit_count(),ranges(U))
print("smallest pending by bit count",
      sorted(((U&b).bit_count(),p) for p,b in bands.items() if U&b and U&b!=seen.get(p))[:25])
print("seconds",round(monotonic()-start,2))
```
