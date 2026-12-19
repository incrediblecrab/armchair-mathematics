```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

n, p = 8266, 4133
U = np.uint64
one = sum(1 << (16*j) for j in range(4))
high = U(one << 15)
lane = U(65535)
odd_lanes = U((65535 << 16) | (65535 << 48))
tic = monotonic()

def pack(v):
    return U(sum(int(a) << (16*j) for j,a in enumerate(v)))

def cols(q, ks):
    out = []
    for k in ks:
        b = (-1)**k * comb(n,k) % q
        out.append(pack([b*pow(k-p,j,q)%q for j in range(4)]))
    return out

def add(x,y,q):
    s = x+y
    return s-(((s+U((32768-q)*one)) & high) >> U(15))*U(q)

def sums(cc,q):
    x = np.empty(1 << len(cc),dtype=U)
    x[0] = 0
    for j,c in enumerate(cc):
        x[1<<j:2<<j] = add(x[:1<<j],c,q)
    return x

def target(x,q):
    a,b = x & lane,(x >> U(32)) & lane
    return ((x & odd_lanes) | np.where(a,U(q)-a,U(0)) |
            (np.where(b,U(q)-b,U(0)) << U(32)))

def neg(x,q):
    return pack([(-((int(x) >> (16*j)) & 65535)) % q for j in range(4)])

# For each z[i], emit EVERY index of a matching value in sorted x,
# including distinct subset masks that happened to have identical signatures.
def matches(x,z):
    a = np.searchsorted(x,z)
    i = np.flatnonzero(x[np.minimum(a,len(x)-1)] == z)
    for k,end in zip(i,np.searchsorted(x,z[i],side="right")):
        for j in range(a[k],end):
            yield j,k

def projected(q,ks):
    cc = cols(q,ks)
    cut = len(cc)//2
    low,hi = sums(cc[:cut],q),sums(cc[cut:],q)
    perm = np.argsort(hi)
    sv = (hi[perm] >> U(48)).astype(np.int32)
    order = np.tile(perm,2)
    sv = np.concatenate((sv,sv+q))
    base = (low >> U(48)).astype(np.int32)
    hits = []
    seen = 0
    # The cubic coordinate is unchanged under reflection plus negation.
    # Generate just one range of it at a time, never storing 2^27 keys.
    for bot in range(0,q,12):
        top = min(bot+12,q)
        start = np.searchsorted(sv,bot+q-base)
        end = np.searchsorted(sv,top+q-base)
        count = end-start
        off = np.cumsum(count)-count
        i = np.repeat(np.arange(len(low)),count)
        j = order[np.arange(len(i))+np.repeat(start-off,count)]
        x = add(low[i],hi[j],q)
        assert np.all((x >> U(48)) >= bot) and np.all((x >> U(48)) < top)
        masks = i | (j << cut)
        s = np.argsort(x)
        x,masks = x[s],masks[s]
        for a,b in matches(x,target(x,q)):
            hits.append((int(masks[a]),int(masks[b])))
        seen += len(x)
    assert seen == 1 << len(ks)
    assert (0,0) in hits and set(hits) == {(r,l) for l,r in hits}
    return hits

outer = list(range(274,289))
inner = list(range(3989,p-132))
ks = outer+inner
assert len(ks) == 27
hits = projected(3989,ks)
lowmask = (1<<len(outer))-1
print("3989: complete ordered pair assignments",len(hits),
      "palindromic",sum(l==r for l,r in hits),
      "distinct outer projections",len({(l&lowmask,r&lowmask) for l,r in hits}),
      "elapsed",round(monotonic()-tic,1),flush=True)

# Join the entire 3989 relation to the next outer prime, rather than
# enumerating 2^30 subsets per side at 7963 independently.
q = 7963
new = list(range(289,n-q+1))
fixed = sums(cols(q,outer),q)
x = sums(cols(q,new),q)
order = np.argsort(x)
y = target(x,q)
x = x[order]
cache = {}
joined = []
for l,r in hits:
    ll,rr = l&lowmask,r&lowmask
    key = ll,rr
    if key not in cache:
        d = add(target(fixed[rr],q),neg(fixed[ll],q),q)
        cache[key] = [(int(order[i]),int(j)) for i,j in matches(x,add(y,d,q))]
    for a,b in cache[key]:
        joined.append((l | (a<<len(ks)),r | (b<<len(ks))))

assert (0,0) in joined and set(joined) == {(r,l) for l,r in joined}
ks += new
used = 0
for l,r in joined:
    used |= l|r
print("3989 + 7963: complete ordered pair assignments",len(joined),
      "palindromic",sum(l==r for l,r in joined))
print("still possibly occupied indices:",[k for i,k in enumerate(ks) if used>>i&1])
if len(joined)<=40:
    print("surviving masks in bit order [274..288,3989..4000,289..303]:",joined)
print("elapsed",round(monotonic()-tic,1))
```
