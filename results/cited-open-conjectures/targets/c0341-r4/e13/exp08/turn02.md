```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# D[p]: shortest parity-p hub-to-hub walk with no intermediate hub.
# A simple odd cycle meets 0, 1, 2, or 3 distinct hubs, so we need
# only the one-, two-, and three-hub tests below.
def grow(w):
    if len(w) == 6:
        yield w
        return
    for d in (range(2, 15, 2) if not w else (14-w[-1], 16-w[-1])):
        if 2 <= d <= 14:
            yield from grow(w+(d,))
words = list(grow(()))
def rimdist(i,j,p):
    d = (j-i) % 15
    return d if d % 2 == p else 15-d
def D(a,b,offset,p):
    ans = 5 if offset and p else 100
    for i,e in enumerate(a):
        for j,f in enumerate(b):
            for u in (e,15-e):
                for v in (f,15-f):
                    ans = min(ans,u+v+rimdist(i,offset+j,(p-u-v)%2))
    return ans
ws = [a for a in words if D(a,a,0,1) >= 15]
n = len(ws)
D0,D1 = [np.array([[D(a,b,5,p) for b in ws] for a in ws],dtype=np.int16)
         for p in (0,1)]
both = D0+D1 >= 15
legal = both[:,:,None] & both[None,:,:] & both.T[:,None,:]
for p,q,r in product(range(2),repeat=3):
    if (p+q+r)%2:
        x,y,z = [(D0,D1)[i] for i in (p,q,r)]
        legal &= x[:,:,None]+y[None,:,:]+z.T[:,None,:] >= 15
idx = np.flatnonzero(legal)
print("triangle: raw arc words, single-hub survivors, legal ordered triples:",
      len(words),n,len(idx),flush=True)

# Every unscaled (13:6) rim law consists of twelve size-7 masks and
# one size-6 mask. The latter's three missing edges determine the law.
full = (1<<15)-1
def gap(m):
    return full ^ (m | (m>>1) | ((m&1)<<14))
st = [m for m in range(1<<15) if not (m & ((m>>1)|((m&1)<<14)))]
mx = {gap(m):m for m in st if m.bit_count()==7}
sx = {gap(m):m for m in st if m.bit_count()==6}
laws = [sum(1<<((j+5*t)%15) for t in range(3)) for j in range(5)]
assert len(sx)==140 and all(g in sx for g in laws)
hs = [sum(1<<i for i in c) for c in combinations(range(13),6)]
H = np.array(hs)
pc = np.array([m.bit_count() for m in range(1<<13)],dtype=np.int8)
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
compat = [pack(pc[H & h] <= 2) for h in hs]
def bank(g):
    masks = [sx[g]]+[mx[1<<i] for i in range(15) if not (g>>i)&1]
    rim = [sum(((m>>i)&1)<<c for c,m in enumerate(masks)) for i in range(15)]
    assert len(masks)==13 and all(x.bit_count()==6 for x in rim)
    z = pc[H[:,None] & np.array(rim)]
    out = []
    for h in range(3):
        v = z[:,[(5*h+i)%15 for i in range(6)]]
        a = []
        for w in ws:
            l = 6-np.array(w)//2
            good = ((l<=v)&(v<=l+1)).all(axis=1)
            ids = tuple(map(int,np.flatnonzero(good)))
            a.append((len(ids),pack(good),ids))
        out.append(a)
    return out
banks = [bank(g) for g in laws]
@lru_cache(maxsize=24000)
def viable_pairs(a, bmask):
    return tuple((i,compat[i]&bmask) for i in a if compat[i]&bmask)
def fits(B, abc):
    a,b,c = sorted((B[h][v] for h,v in enumerate(abc)),key=lambda t:t[0])
    if not a[0]:
        return False
    for i,js in viable_pairs(a[2],b[1]):
        ks = compat[i] & c[1]
        if ks:
            while js:
                bit = js & -js
                if compat[bit.bit_length()-1] & ks:
                    return True
                js -= bit
    return False

# Include hard cases, not just a uniform sample: select bottlenecks
# by the product of the three allowable hub-list sizes in the first law.
sizes = [np.array([a[0] for a in v],dtype=np.int64) for v in banks[0]]
scores = (sizes[0][:,None,None]*sizes[1][None,:,None]*sizes[2][None,None,:]).ravel()[idx]
rng = np.random.default_rng(60015)
m = min(1500,len(idx))
samp = rng.choice(idx,m,replace=False)
hard = idx[np.lexsort((rng.random(len(idx)),scores))[:m]]
def abc(i):
    i = int(i)
    return (i//(n*n),i//n%n,i%n)
for label,ids in (("uniform",samp),("small lists",hard)):
    counts = Counter()
    miss = None
    for i in ids:
        t = abc(i)
        ok = tuple(fits(b,t) for b in banks)
        counts[sum(ok)] += 1
        if not any(ok) and miss is None:
            miss = tuple(ws[j] for j in t)
    print(label,"number of extendible equally-spaced-gap laws:",sorted(counts.items()),
          "first miss:",miss,flush=True)
```
