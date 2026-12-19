```python
from math import comb
from random import Random
from functools import lru_cache
from time import monotonic
import numpy as np

P = 2470802868028531
rng = Random(62121205)
start = monotonic()

def seed(l, b):
    # Bits from the split outwards: left omissions, right inclusions.
    x, y = 30-l.bit_count(), b.bit_count()
    h = tuple(tuple((a & ((1 << j)-1)).bit_count() for j in range(1,n+1))
              for a,n in ((l,30),(b,32)))
    return (x,y,h,l,b)

def compatible(g,h):
    t = -min(g[0]+h[0]-42, 20-g[1]-h[1])
    return t <= 0 or any(a+b-j >= t for s in (0,1)
                         for j,(a,b) in enumerate(zip(g[2][s],h[2][s]),1))

def mask62(g):
    return hex((((1<<30)-1) ^ int(f"{g[3]:030b}"[::-1],2)) | (g[4]<<30))

# One seed per rank generates exactly that rank's outsiders from the
# other optimal product Q (cut 32). These 20 seeds are always optional.
Q = {}
for r in range(22,42):
    x = max(21,r-10)-1
    y = r-x
    g = seed(((1<<(30-x))-1)<<x, 3 | (((1<<(y-2))-1)<<(34-y)))
    tag = int(x==20) + 2*int(y==11)
    Q[r] = (g,tag,comb(30,x)*comb(30,y-2))
assert all(compatible(g,h) for g,_,_ in Q.values() for h,_,_ in Q.values())
assert sum(t[2] for t in Q.values()) == 1018506975698355

# Each byte stores one prefix ceiling. Crossing events for different
# generators intersect by pointwise minimum, independently on each arm.
def pack(a):
    return int.from_bytes(bytes(a),"little")
full = {n:pack(range(1,n+1)) for n in (30,32)}
high = {n:pack([128]*n) for n in (30,32)}
def meet(a,b,n):
    t = ((a | high[n])-b) & high[n]
    return a ^ ((a^b) & (t-(t>>7)))

@lru_cache(None)
def ways(n, cap, first00=False):
    # Exact lattice-path DP by rank, with counts packed 34 bits apart.
    v = 1
    for j,c in enumerate(cap.to_bytes(n,"little")):
        if not first00 or j>=2:
            v += v<<34
        v &= (1<<(34*(c+1)))-1
    return tuple((v>>(34*k)) & ((1<<34)-1) for k in range(n+1))

def ceilings(g,off):
    return tuple(pack(min(j,j-h+off) for j,h in enumerate(arm,1)) for arm in g[2])

def intersections(eligible):
    # All subset intersections of two prefix ceilings, without recomputing
    # either arm from scratch. Yield the empty intersection as well.
    out = [(0,full[30],full[32])]
    for i,(l,b) in eligible:
        out += [(s|(1<<i),meet(a,l,30),meet(c,b,32)) for s,a,c in out]
    return out

def zeta(a,m):
    for i in range(m):
        block = a.reshape(-1,2,1<<i)
        block[:,1,:] += block[:,0,:]

def batch(gs):
    m = len(gs)
    N = 1<<m
    idx = np.arange(N)
    rank = [g[0]+g[1] for g in gs]
    sign = np.array([(-1)**i.bit_count() for i in range(N)],dtype=np.int64)
    feasible = np.ones(N,bool)
    same_inc = np.zeros(N,bool)
    adjacent = np.zeros(N,bool)
    def dominates(g,h):
        return g[0]>=h[0] and all(g[0]+a>=h[0]+b for s in (0,1)
                                  for a,b in zip(g[2][s],h[2][s]))
    for i,g in enumerate(gs):
        assert compatible(g,g)
        for j,h in enumerate(gs[:i]):
            both = ((idx>>i)&(idx>>j)&1).astype(bool)
            if not compatible(g,h):
                feasible &= ~both
            elif abs(rank[i]-rank[j])==1:
                adjacent |= both
            elif rank[i]==rank[j] and not dominates(g,h) and not dominates(h,g):
                same_inc |= both

    # f permits Q-seeds to delete the x=21 and/or y=10 product
    # boundary when coordinates 31,32 are both zero. Exactly four cases.
    remain = np.zeros((4,N),dtype=np.int64)
    for u in range(3):
        xs = [x for x in range(21,31) if min(2,x-21)==u]
        for v in range(3):
            ys = [y for y in range(11) if min(2,10-y)==v]
            elig = []
            for i,g in enumerate(gs):
                t = -min(u+g[0]-21,v+10-g[1])
                if t>0:
                    elig.append((i,ceilings(g,t-1)))
            for s,l,b in intersections(elig):
                left = sum(ways(30,l)[30-x] for x in xs)
                if not left:
                    continue
                right = sum(ways(32,b)[y] for y in ys)
                right00 = sum(ways(32,b,True)[y] for y in ys)
                for f in range(4):
                    omit = ((f&1) and u==0) or ((f&2) and v==0)
                    remain[f,s] += left*(right-(right00 if omit else 0))
    remain *= sign
    zeta(remain,m)
    assert remain[0,0]==P and P-remain[3,0]==sum(t[2] for t in Q.values())

    # Union of actual rank cones, not just the generator profiles.
    gain = np.zeros(N,dtype=np.int64)
    overlap = {}
    for r in sorted(set(rank)):
        qx = max(21,r-10)
        overlap[r] = np.zeros(N,dtype=np.int64)
        for x in (qx-2,qx-1):
            y = r-x
            elig = [(i,ceilings(g,x-g[0])) for i,g in enumerate(gs)
                    if rank[i]==r and x>=g[0]]
            for s,l,b in intersections(elig)[1:]:
                # Use complemented arm bits to turn lower bounds into ceilings.
                left = ways(30,l)[x]
                gain[s] += left*ways(32,b)[32-y]
                if x==qx-1:
                    overlap[r][s] += left*ways(32,b,True)[32-y]
        overlap[r] *= -sign
        zeta(overlap[r],m)
    gain *= -sign
    zeta(gain,m)

    # Given an irregular selection and f, include every compatible Q
    # rank whose deletion tag is permitted. No extra cost is incurred.
    added = np.tile(gain,(4,1))
    avail = {}
    for r,(h,tag,w) in Q.items():
        bad = sum(1<<i for i,g in enumerate(gs) if not compatible(g,h))
        avail[r] = (idx&bad)==0
        extra = (w-overlap.get(r,0))*avail[r]
        for f in range(4):
            if tag & ~f == 0:
                added[f] += extra
    score = added+remain-P
    assert score[3,0]==score[0,0]==0
    stats = {}
    for label,valid in (("nonempty",idx!=0),("incomparable",same_inc),
                        ("adjacent",adjacent),("both",same_inc&adjacent)):
        cand = np.flatnonzero(valid & feasible)
        if not len(cand):
            continue
        f,k = np.unravel_index(np.argmax(score[:,cand]),(4,len(cand)))
        s = int(cand[k])
        qs = [r for r,(h,t,w) in Q.items() if not (t & ~int(f)) and avail[r][s]]
        stats[label] = (int(score[f,s]),int(added[f,s]),P-int(remain[f,s]),
                        [mask62(g) for i,g in enumerate(gs) if s>>i&1],qs)
    ways.cache_clear()
    return int(feasible.sum()),stats

def make_batch(j,m):
    # Correlated arbitrary 62-bit paths, with a forced self-witness but
    # no right-justification or checkpoint assumption in the scoring.
    center = (30,31,32)[j%3]
    side = rng.randrange(2)
    k0 = rng.randint(4,17)
    noise = rng.choice((3,8,16,40,80))
    bias = rng.choice((-1,0,1))
    base = [[bias*i+noise*rng.random() for i in range(n)] for n in (30,32)]
    gs,seen = [],set()
    for attempt in range(5000):
        i = len(gs)
        r = center+(-1,0,0,1)[i%4]
        d = 1+rng.randrange(2)
        x = max(21,r-10)-d
        y = r-x
        s = side if j%3==0 or rng.random()<0.7 else 1-side
        k = max(4,k0+rng.randint(-3,3))
        masks = []
        for a,(n,total) in enumerate(((30,30-x),(32,y))):
            order = sorted(range(n),key=lambda p:base[a][p]+rng.random()*noise/2)
            if a==s:
                need = (k+2*d+1)//2+rng.randrange(2)
                if not max(0,total-(n-k))<=need<=min(k,total):
                    break
                chosen = [p for p in order if p<k][:need]+[p for p in order if p>=k][:total-need]
            else:
                chosen = order[:total]
            masks.append(sum(1<<p for p in chosen))
        if len(masks)!=2 or tuple(masks) in seen:
            continue
        g = seed(*masks)
        if not compatible(g,g) or (x==max(21,r-10)-1 and g[4]&3==3):
            continue
        seen.add(tuple(masks))
        gs.append(g)
        if len(gs)==m:
            return gs
    return gs

best = {}
completed = feasible_total = subsets_total = seed_total = 0
for j in range(160):
    if monotonic()-start>235:
        break
    gs = make_batch(j,11)
    if len(gs)<4:
        continue
    nf,rec = batch(gs)
    completed += 1
    feasible_total += nf
    seed_total += len(gs)
    subsets_total += 1<<len(gs)
    for key,row in rec.items():
        if key not in best or row[0]>best[key][0]:
            best[key] = row
    if rec["nonempty"][0]>0 or (completed%25==0):
        print("batch",completed,"best nonempty net",best["nonempty"][0],
              "elapsed",round(monotonic()-start,1),flush=True)
    if rec["nonempty"][0]>0:
        break
print("batches, irregular seeds (with repetition), subsets, compatible subsets:",
      completed,seed_total,subsets_total,feasible_total)
for key,(net,add,loss,irr,qs) in best.items():
    print(key,"net/add/delete/family size",net,add,loss,P+net,
          "irregular masks (bit zero = point 1)",irr,"Q ranks",qs)
```
