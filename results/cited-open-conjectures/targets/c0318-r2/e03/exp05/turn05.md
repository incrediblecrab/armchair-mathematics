```python
from functools import cache
from time import monotonic
import numpy as np

start = monotonic()
n = 14
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
cb = {p:1<<k for k,p in enumerate(ch)}
@cache
def triang(i,j):
    if j-i<=1:
        return (0,)
    return tuple(a|b|cb.get((i,k),0)|cb.get((k,j),0)
                 for k in range(i+1,j) for a in triang(i,k) for b in triang(k,j))
T = sorted(triang(0,n-1))
assert len(T)==len(set(T))==208012 and all(t.bit_count()==11 for t in T)
triang.cache_clear()
rotbit = [cb[tuple(sorted(((i+2)%n,(j+2)%n)))] for i,j in ch]
tab = []
for k in range(0,len(ch),8):
    part = rotbit[k:k+8]
    tab.append([sum(b for j,b in enumerate(part) if s>>j&1) for s in range(256)])
def rotate(t):
    r = 0
    for table in tab:
        r |= table[t&255]
        t >>= 8
    return r
q = cb[0,2]
Q = [t for t in T if t&q]
assert len(Q)==58786
seen = set()
bundles = []
sizes = np.zeros((8,2),dtype=int)
for t in T:
    if t in seen:
        continue
    orbit = [t]
    u = rotate(t)
    while u!=t:
        orbit.append(u)
        u = rotate(u)
    assert len(orbit)==7 and t==min(orbit)
    seen.update(orbit)
    B = tuple(u for u in orbit if not u&q)
    good = all(u&v for j,u in enumerate(B) for v in B[:j])
    sizes[len(B),int(good)] += 1
    if B and good:
        bundles.append((t,B))
assert len(seen)==len(T) and (sizes.sum(axis=1)@np.arange(8))==len(T)-len(Q)
del seen,T
bundles.sort(key=lambda p:(-len(p[1]),p[0]))
v = len(bundles)
w = [len(B) for _,B in bundles]
print("n=14 +2 orbits after deleting every (0,2)-star member;",
      "size: [internally conflicting, admissible]",sizes.tolist(),
      "nonempty admissible bundles",v,"their total weight",sum(w),flush=True)

# Slots k*v+i represent the kth outsider in bundle i, or padding. Star
# members have their own slots after the seven bundle layers.
layout = [B[k] if k<len(B) else 0 for k in range(7) for _,B in bundles]+Q
def toint(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def flag(pred):
    return toint(np.fromiter(map(pred,layout),dtype=np.uint8,count=len(layout)))
padding = flag(lambda t:not t)
inc = [flag(lambda t,b=1<<j:bool(t&b)) for j in range(len(ch))]
allslots = (1<<len(layout))-1
allb = (1<<v)-1
allq = (1<<len(Q))-1
compat, N, loss = [],[],[]
for i,(_,B) in enumerate(bundles):
    met = allslots
    for t in B:
        u,s = t,0
        while u:
            b = u & -u
            s |= inc[b.bit_length()-1]
            u ^= b
        met &= s
    met |= padding
    c = allb
    for k in range(7):
        c &= met & allb
        met >>= v
    assert (c>>i)&1
    compat.append(c)
    N.append(allq^met)
    loss.append(N[-1].bit_count())
for i in np.linspace(0,v-1,7,dtype=int).tolist():
    B = bundles[i][1]
    assert loss[i]==sum(any(not (s&t) for t in B) for s in Q)
    for j in range(0,v,211):
        assert ((compat[i]>>j)&1)==all(s&t for s in B for t in bundles[j][1])
print("exact neighborhood range",min(loss),max(loss),
      "best one-bundle gain",max(a-b for a,b in zip(w,loss)),
      "graph ready in seconds",round(monotonic()-start,1),flush=True)

def indices(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b
wm = [sum(1<<j for j,a in enumerate(w) if a==k) for k in range(1,8)]
def weight(z):
    return sum(k*(z&g).bit_count() for k,g in enumerate(wm,1))
def cover(pool):
    # Each class is mutually conflicting, so it contributes at most its
    # heaviest bundle. Indices were sorted by nonincreasing weight.
    classes = []
    cost = 0
    while pool:
        cand, group = pool,0
        cost += w[(pool&-pool).bit_length()-1]
        while cand:
            b = cand & -cand
            i = b.bit_length()-1
            group |= b
            cand &= ~compat[i]
        pool ^= group
        classes.append(group)
    return cost,classes
def hit(sel):
    assert all(compat[i]>>j&1 for i in sel for j in sel)
    nb = 0
    for i in sel:
        nb |= N[i]
    size = len(Q)+sum(w[i] for i in sel)-nb.bit_count()
    if size>len(Q):
        print("HIT: orbit identifiers (smallest full-orbit triangulation;",
              "chord bit indices in lexicographic endpoint order)",
              [bundles[i][0] for i in sel],"distinct neighbors",nb.bit_count(),
              "completed size",size,flush=True)
    return size

pool = allb
worst = -len(Q)
for rd in range(30):
    cost,classes = cover(pool)
    rem = 0
    margins = []
    for i in indices(pool):
        upper = min(cost,weight(compat[i]&pool))-loss[i]
        if upper>0:
            rem |= 1<<i
        else:
            margins.append(upper)
    if margins:
        worst = max(worst,max(margins))
    print("peel",rd,"active",pool.bit_count(),"conflict classes",len(classes),
          "cover upper on outsider weight",cost,"left for positive gain",rem.bit_count(),
          "max upper gain among eliminated",max(margins,default=None),flush=True)
    if rem==pool and rem:
        # Refine the cover separately for each anchor's compatible region.
        rem = 0
        for i in indices(pool):
            local,_ = cover(pool&compat[i])
            if local>loss[i]:
                rem |= 1<<i
            else:
                worst = max(worst,local-loss[i])
        print("after anchor-specific covers",rem.bit_count(),flush=True)
    if not rem or rem==pool:
        pool = rem
        break
    pool = rem
if not pool:
    print("EXACT completed optimum",len(Q),"attained by no outsiders;",
          "upper on gain for every nonempty selection",worst,flush=True)
else:
    best = len(Q)
    for i in indices(pool):
        cand = pool&compat[i]&~(1<<i)
        sel = [i]
        while cand:
            b = cand&-cand
            j = b.bit_length()-1
            sel.append(j)
            cand = (cand^b)&compat[j]
        best = max(best,hit(sel))
    print("unresolved anchors",pool.bit_count(),"their total weight",weight(pool),
          "best feasible completion including empty",best,flush=True)
```
