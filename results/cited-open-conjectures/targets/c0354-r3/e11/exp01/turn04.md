```python
from math import comb
from functools import cache
from time import monotonic
import numpy as np

start = monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def K(t,i):
    return sum(C(t+2*i,j) for j in range(i+1))
def P(p,q):
    return max(K(p,i)*K(q,6-i) for i in range(7))

ts = [(a,j-a) for j in range(6) for a in range(j+1)]
boxes = [4096,1586,1586,794,614,794,299,285,285,299,79,56,56,56,79,13,11,9,9,11,13]
pairs = [(p,q) for q in range(2,149) for p in range(2,q+1)
         if sum(C(p,a)*C(q,b)*z for (a,b),z in zip(ts,boxes)) > P(p,q)]
assert len(pairs) == 3200
target = np.array([P(*t) for t in pairs],np.int64)
W = np.array([[C(p,a)*C(q,b) for p,q in pairs] for a,b in ts],np.int64)
best = np.array(boxes,dtype=np.int64) @ W

words = np.arange(4096,dtype=np.int32)
cnt = np.array([int(i).bit_count() for i in words],np.int8)
peak = np.zeros((4096,4096),np.int8)
for k in range(1,13):
    v = cnt[words & ((1<<k)-1)]
    np.maximum(peak,v[:,None]+v[None,:]-k,out=peak)
pieces = [words[peak.diagonal() >= np.maximum(2*a,2*cnt+2*b-12)] for a,b in ts]
u = np.concatenate(pieces)
ty = np.repeat(np.arange(len(ts)),list(map(len,pieces)))
aa,bb = np.array(ts,np.int8)[ty].T
k = cnt[u]
lut = {}; reps = []; inv = []
for i,ui in enumerate(u):
    conflict = peak[ui,u] < np.maximum(aa[i]+aa,k[i]+k+bb[i]+bb-12)
    assert not conflict[i]
    key = np.packbits(conflict,bitorder="little").tobytes()
    if key not in lut:
        lut[key] = len(reps)
        reps.append(i)
    inv.append(lut[key])
r = np.array(reps)
m = len(r)
adj = np.empty((m,m),np.uint8)
for i,key in enumerate(lut):
    adj[i] = np.unpackbits(np.frombuffer(key,np.uint8),bitorder="little")[r]
del lut,peak
mult = np.zeros((m,len(ts)),np.int64)
np.add.at(mult,(inv,ty),1)
deg = adj.sum(axis=1,dtype=np.int32)
assert m == 9521 and deg.sum() == 2*8719586
print("Conflict graph verified; vertices / degree range / isolated:",
      m,(int(deg.min()),int(deg.max())),int(sum(deg==0)),flush=True)

def certificate(p,q,style):
    # Closed-neighborhood twins are NOT merged: only identical open
    # conflict neighborhoods were merged, so a class takes its full weight.
    w = mult @ np.array([C(p,a)*C(q,b) for a,b in ts],np.int64)
    if style == 0:
        order = np.lexsort((np.arange(m),deg,-w))
    elif style == 1:
        order = np.lexsort((np.arange(m),-w,deg))
    else:
        order = np.lexsort((np.arange(m),deg,-w/(1.+deg)))
    positive = order[w[order]>0]
    v = len(positive)
    permuted = [int.from_bytes(np.packbits(adj[i,positive],bitorder="little").tobytes(),"little")
                for i in positive]
    remain = list(map(int,w[positive]))
    avail = (1<<v)-1
    program = []
    cost = 0
    while avail:
        z = avail
        clique = []
        while z:
            bit = z & -z
            j = bit.bit_length()-1
            clique.append(j)
            z &= permuted[j]
        pay = min(remain[j] for j in clique)
        anchor = next(j for j in clique if remain[j]==pay)
        cost += pay
        for j in clique:
            remain[j] -= pay
            if remain[j]==0:
                avail ^= 1<<j
        if len(clique)>1:
            block = positive[clique]
            # Each row of the integer certificate must be an actual clique.
            assert all(np.all(adj[x,block[h+1:]]) for h,x in enumerate(block[:-1]))
            program.append((int(positive[anchor]),block[block!=positive[anchor]]))
        else:
            program.append((int(positive[anchor]),None))
    return cost,program

def replay(ids,program):
    # Pay each anchor's exact outstanding weight. All its clique partners
    # lose up to that amount. Charge any remaining weight as singleton rows.
    weights = np.ascontiguousarray(mult @ W[:,ids])
    val = np.zeros(len(ids),np.int64)
    for i,other in program:
        if other is None:
            continue  # singleton cost can equivalently be charged at the end
        pay = weights[i].copy()
        val += pay
        weights[i] = 0
        weights[other] = np.maximum(0,weights[other]-pay)
    return val+weights.sum(axis=0)

seeds = [(10,10),(2,2),(4,9),(20,30),(3,3),(8,40),(5,5),(2,8),
         (40,40),(3,17),(5,12),(8,8),(2,3),(12,20)]
for style in range(3):
    for p,q in seeds:
        ids = np.flatnonzero(best>target)
        if not len(ids) or monotonic()-start>252:
            break
        cost,program = certificate(p,q,style)
        # Keep the seed even if it already closed for the replay identity.
        si = pairs.index((p,q))
        assert int(replay(np.array([si]),program)[0]) == cost
        for pos in range(0,len(ids),320):
            ii = ids[pos:pos+320]
            best[ii] = np.minimum(best[ii],replay(ii,program))
        print("style, seed, bound/P, remaining, seconds:",style,(p,q),(cost,P(p,q)),
              int(sum(best>target)),round(monotonic()-start,1),flush=True)
    if not np.any(best>target) or monotonic()-start>252:
        break
rem = [pairs[i] for i in np.flatnonzero(best>target)]
print("Unresolved by q (decades):",
      [(j,sum(j<=q<j+10 for p,q in rem)) for j in range(0,100,10)],flush=True)
print("First unresolved, upper and P:",
      [(pairs[i],int(best[i]),int(target[i])) for i in np.flatnonzero(best>target)[:35]])
```
