```python
from itertools import combinations, islice
from time import monotonic
import numpy as np

# The unrestricted SAT result gives a lower bound of 11 for the longest
# blue AP in every word. Check whether that bound is attained in this
# same family, rather than reporting the observed 12 as an optimum.
rng = np.random.default_rng(41303)
n, m = 25, 192
cap = [4,3,3,3,3,3,3,3]
red = np.array([[(a-b)%8 in (1,4,7) for b in range(8)] for a in range(8)])
upper = np.triu(np.ones((n,n),bool),1)
base = 1 << 23
assert base > 4457400  # binom(25,11)
def counts(w):
    edge = upper & ~red[w[:,:,None],w[:,None,:]]
    # Low field: one innermost blue edge. High field: an innermost
    # right-to-left-to-right triple (j,i,h with i<h<j).
    inner = edge.cumsum(axis=2,dtype=np.int64) - edge
    v = edge * (1 + base*inner)
    for s in range(3,12):
        if s % 2:
            v = (v[:,::-1,:].cumsum(axis=1)[:,::-1,:] - v)*edge
        else:
            v = (v.cumsum(axis=2) - v)*edge
    total = v.sum(axis=(1,2))
    return total % base, total // base

def literal(w,k):
    lo,hi = 0,k-1
    order = []
    while lo<=hi:
        order.append(lo)
        if lo<hi:
            order.append(hi)
        lo,hi = lo+1,hi-1
    it = combinations(range(n),k)
    cnt,first = 0,None
    while part := list(islice(it,16000)):
        q = np.array(part,np.uint8)[:,order]
        b = ~red[w[q[:,:-1]],w[q[:,1:]]].any(axis=1)
        cnt += int(b.sum())
        if first is None and b.any():
            first = (q[np.flatnonzero(b)[0]]+1).tolist()
    return cnt,first

def longest(w):
    A,B = {},{}
    for d in range(1,n):
        for i in range(n-d):
            j = i+d
            if not red[w[i],w[j]]:
                A[i,j] = 1+max((B.get((h,j),1) for h in range(i+1,j)),default=1)
                B[i,j] = 1+max((A.get((i,h),1) for h in range(i+1,j)),default=1)
    return max(A.values(),default=1)

seeds = np.array([list(map(int,s)) for s in
                  ("6660000333222111555444777","1663131603540400572724752")],np.uint8)
assert all(np.bincount(w,minlength=8).tolist()==cap for w in seeds)
c,d = counts(seeds)
assert list(c)==[165,291]
assert literal(seeds[0],12)[0]==d[0]
print("seed counts (AP11,AP12)",list(zip(c.tolist(),d.tolist())),flush=True)

w = seeds[np.arange(m)%2].copy()
iota = np.arange(n)[None,:]
walk = np.arange(m)
weight = np.array([0.05,0.4,1.5,4.0])[walk%4]
def energy(c,d):
    return np.log1p(c) + weight*np.log1p(d)
c,d = counts(w)
en = energy(c,d)
elite, elite_en = w.copy(),en.copy()
bi = np.lexsort((c,d))[0]
bw = w[bi].copy()
best = int(d[bi]),int(c[bi])
def mutate(w):
    a,b = np.sort(rng.integers(0,n,(2,m)),axis=0)[:,:,None]
    p = rng.random((m,1))
    # Swap, reverse, relocate one vertex, or exchange adjacent intervals.
    swap = np.where(iota==a,b,np.where(iota==b,a,iota))
    rev = np.where((a<=iota)&(iota<=b),a+b-iota,iota)
    left = np.where((a<=iota)&(iota<b),iota+1,np.where(iota==b,a,iota))
    right = np.where((a<iota)&(iota<=b),iota-1,np.where(iota==a,b,iota))
    x,y,z = np.sort(rng.integers(0,n+1,(3,m)),axis=0)[:,:,None]
    cut = np.where((x<=iota)&(iota<x+z-y),iota+y-x,
                   np.where((x+z-y<=iota)&(iota<z),iota-(z-y),iota))
    ix = np.where(p<.19,swap,np.where(p<.32,rev,
                  np.where(p<.51,left,np.where(p<.70,right,cut))))
    return np.take_along_axis(w,ix,axis=1)

start = monotonic()
step = 0
while best[0] and monotonic()-start<110:
    step += 1
    v = mutate(w)
    cc,dd = counts(v)
    k = np.lexsort((cc,dd))[0]
    pair = int(dd[k]),int(cc[k])
    if pair<best:
        best,bw = pair,v[k].copy()
        print("improved AP12,AP11",pair,"longest",longest(bw),
              ''.join(map(str,bw)),flush=True)
    ev = energy(cc,dd)
    imp = ev<elite_en
    elite[imp],elite_en[imp] = v[imp],ev[imp]
    phase = ((step + 11*(walk//4))%128)/127
    temp = .035 + .47*(1-phase)**2*(1+.6*weight)
    take = ev-en < -temp*np.log(rng.uniform(1e-15,1,m))
    w[take],en[take] = v[take],ev[take]
    if step%128==0:
        # Keep distinct basins, and share a few elites within each objective.
        for g in range(4):
            group = walk[walk%4==g]
            rank = group[np.argsort(elite_en[group])]
            dest = rank[-12:]
            src = rng.choice(rank[:12],len(dest))
            elite[dest],elite_en[dest] = elite[src].copy(),elite_en[src].copy()
        w,en = elite.copy(),elite_en.copy()

tri = sum(all(red[bw[i],bw[j]] for i,j in combinations(s,2))
          for s in combinations(range(n),3))
v11,p11 = literal(bw,11)
v12,p12 = literal(bw,12)
L = longest(bw)
assert (v12,v11)==best and tri==0 and (v12==0)==(L<=11)
assert np.bincount(bw,minlength=8).tolist()==cap
print("proposals",m*step,"word",''.join(map(str,bw)),"red triangles",tri,
      "exact longest",L,"direct AP11 count",v11,"direct AP12 count",v12,
      "first AP11 traversal",p11,"first AP12 traversal",p12,flush=True)
```
