```python
from functools import cache
from time import monotonic
import numpy as np

# Determine the best NONEMPTY orbit selection, not just whether it beats Q.
start = monotonic()
n = 14
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
cb = {p:1<<k for k,p in enumerate(ch)}
@cache
def tri(i,j):
    if j-i<=1:
        return (0,)
    return tuple(a|b|cb.get((i,k),0)|cb.get((k,j),0)
                 for k in range(i+1,j) for a in tri(i,k) for b in tri(k,j))
T = sorted(tri(0,13))
tri.cache_clear()
assert len(T)==len(set(T))==208012 and all(t.bit_count()==11 for t in T)
q = cb[0,2]
Q = [t for t in T if t&q]
rb = [cb[tuple(sorted(((i+2)%n,(j+2)%n)))] for i,j in ch]
tab = [[sum(b for j,b in enumerate(rb[k:k+8]) if s>>j&1) for s in range(256)]
       for k in range(0,len(ch),8)]
def rotate(t):
    u = 0
    for table in tab:
        u |= table[t&255]
        t >>= 8
    return u
def indices(x):
    while x:
        b = x&-x
        yield b.bit_length()-1
        x ^= b
seen = set()
bundles = []
for t in T:
    if t in seen:
        continue
    orbit = [t]
    for j in range(6):
        orbit.append(rotate(orbit[-1]))
    assert len(set(orbit))==7 and rotate(orbit[-1])==min(orbit)==t
    seen.update(orbit)
    B = tuple(u for u in orbit if not u&q)
    if B and all(u&v for j,u in enumerate(B) for v in B[:j]):
        bundles.append((t,B))
assert len(seen)==len(T)
del seen,T
bundles.sort(key=lambda p:(-len(p[1]),p[0]))
w = [len(B) for _,B in bundles]
v = len(w)
assert v==14454 and sum(w)==69253 and len(Q)==58786
layout = [B[k] if k<len(B) else 0 for k in range(7) for _,B in bundles]+Q
def flag(pred):
    a = np.fromiter(map(pred,layout),dtype=np.uint8,count=len(layout))
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
padding = flag(lambda t:not t)
inc = [flag(lambda t,b=1<<i:bool(t&b)) for i in range(len(ch))]
allb = (1<<v)-1
allq = (1<<len(Q))-1
allslots = (1<<len(layout))-1
C,N = [],[]
for i,(_,B) in enumerate(bundles):
    met = allslots
    for t in B:
        s = 0
        for j in indices(t):
            s |= inc[j]
        met &= s
    met |= padding
    c = allb
    for k in range(7):
        c &= met&allb
        met >>= v
    assert (c>>i)&1
    C.append(c)
    N.append(allq^met)
loss = [s.bit_count() for s in N]
sg = [a-b for a,b in zip(w,loss)]
best = max(sg)
winner = (sg.index(best),)
ties = sg.count(best)
wm = [sum(1<<j for j,a in enumerate(w) if a==k) for k in range(1,8)]
def weight(p):
    return sum(k*(p&b).bit_count() for k,b in enumerate(wm,1))
def cover(p):
    # Sorted heaviest first. Each constructed class contributes at most
    # the weight of its first member to any compatible subfamily.
    ans = 0
    while p:
        s = p
        ans += w[(s&-s).bit_length()-1]
        while s:
            b = s&-s
            j = b.bit_length()-1
            p ^= b
            s &= ~C[j]
    return ans
print("best singleton gain",best,"number attaining it",ties,flush=True)

# Preserve EVERY selection of at least two bundles with gain >= best.
pool = allb
for rnd in range(30):
    cap = cover(pool)
    rem = 0
    for i in indices(pool):
        p = C[i]&pool
        if p.bit_count()>1 and min(cap,weight(p))-loss[i]>=best:
            rem |= 1<<i
    print("round",rnd,"pool",pool.bit_count(),"weight cover",cap,
          "survive basic bound",rem.bit_count(),flush=True)
    if not rem:
        pool = 0
        break
    if rem==pool or rem.bit_count()<=400:
        rem2 = 0
        for i in indices(rem):
            p = C[i]&rem
            # A partner j must pay the UNION of the actual neighborhoods.
            # Recompute the available weight after partners are eliminated.
            while p.bit_count()>1:
                cap_i = min(cap,cover(p))
                if cap_i-loss[i]<best:
                    p = 0
                    break
                if p.bit_count()>1500:
                    break
                p2 = sum(1<<j for j in indices(p)
                         if (N[i]|N[j]).bit_count()<=cap_i-best)
                if p2==p:
                    break
                p = p2
            if p.bit_count()>1:
                rem2 |= 1<<i
        print("survive anchored union bound",rem2.bit_count(),flush=True)
        rem = rem2
    if rem==pool or not rem:
        pool = rem
        break
    pool = rem

nodes = 0
def search(sel,p,x,nb):
    global best,winner,ties,nodes
    nodes += 1
    if nodes%512==0 and monotonic()>start+265:
        raise TimeoutError
    gain = x-nb.bit_count()
    if len(sel)>=2 and gain>=best:
        if gain>best:
            best,winner,ties = gain,sel,0
        ties += 1
    if not p or gain+weight(p)<best:
        return
    cap = cover(p)
    if gain+cap<best:
        return
    # Every extension containing j pays at least |nb union N[j]|.
    p = sum(1<<j for j in indices(p) if x+cap-(nb|N[j]).bit_count()>=best)
    while p and gain+weight(p)>=best:
        b = p&-p
        p ^= b
        j = b.bit_length()-1
        search(sel+(j,),p&C[j],x+w[j],nb|N[j])

complete = True
try:
    if pool:
        search((),pool,0,0)
except TimeoutError:
    complete = False
X = [t for i in winner for t in bundles[i][1]]
assert all(t&u for j,t in enumerate(X) for u in X[:j])
direct = sum(any(not (s&t) for t in X) for s in Q)
assert len(X)-direct==best
print("exhausted",complete,"final pool",pool.bit_count(),"DFS nodes",nodes,
      "best nonempty completed size",len(Q)+best,"gain",best,
      "number of optimal nonempty selections" if complete else "ties seen",ties,
      "outsiders",len(X),"distinct neighbors",direct,flush=True)
print("orbit representatives (minimum chord bitmask)",[bundles[i][0] for i in winner],
      "actual selected outsider chord sets",[[ch[j] for j in indices(t)] for t in X],
      flush=True)
```
