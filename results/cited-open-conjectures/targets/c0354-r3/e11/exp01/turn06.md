```python
from math import comb
from functools import cache
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def K(t,i):
    return sum(C(t+2*i,j) for j in range(i+1))

def I(n,t):
    if t == 0:
        return 1 << n
    i,o = divmod(n-t,2)
    return K(t,i) << o

@cache
def P(h,p,q):
    if min(p,q) == 0:
        return I(h+p+q,max(p,q))
    return max(K(p,i)*K(q,h//2-i) for i in range(h//2+1))

def graph(h):
    ts = [(a,j-a) for j in range(h//2) for a in range(j+1)]
    word = np.arange(1<<h,dtype=np.int32)
    cnt = np.array([int(x).bit_count() for x in word],np.int8)
    peak = np.zeros((len(word),len(word)),np.int8)
    for t in range(1,h+1):
        v = cnt[word & ((1<<t)-1)]
        np.maximum(peak,v[:,None]+v[None,:]-t,out=peak)
    parts = [word[peak.diagonal() >= np.maximum(2*a,2*cnt+2*b-h)] for a,b in ts]
    u = np.concatenate(parts)
    ty = np.repeat(np.arange(len(ts)),list(map(len,parts)))
    a,b = np.array(ts,np.int8)[ty].T
    k = cnt[u]
    lut = {}; reps = []; inv = []
    for i,ui in enumerate(u):
        bad = peak[ui,u] < np.maximum(a[i]+a,k[i]+k+b[i]+b-h)
        assert not bad[i]
        key = np.packbits(bad,bitorder="little").tobytes()
        if key not in lut:
            lut[key] = len(reps)
            reps.append(i)
        inv.append(lut[key])
    adj = np.stack([np.unpackbits(np.frombuffer(key,np.uint8),bitorder="little")[reps]
                    for key in lut])
    assert np.array_equal(adj,adj.T) and not adj.diagonal().any()
    mult = np.zeros((len(reps),len(ts)),np.int64)
    np.add.at(mult,(inv,ty),1)
    return ts,list(map(len,parts)),adj,mult

def cover(adj,deg,w,style):
    ix = np.arange(len(w))
    if style == 0:
        order = np.lexsort((ix,-w,deg))
    elif style == 1:
        order = np.lexsort((ix,deg,-w))
    else:
        ld = adj @ (w>0).astype(np.int32)
        order = np.lexsort((ix,-w,ld))
    v = order[w[order]>0]
    packed = np.packbits(adj[np.ix_(v,v)],axis=1,bitorder="little")
    masks = [int.from_bytes(row.tobytes(),"little") for row in packed]
    weights = list(map(int,w[v]))
    avail = (1<<len(v))-1
    total = 0
    while avail:
        z = avail
        clique = []
        while z:
            bit = z & -z
            j = bit.bit_length()-1
            clique.append(j)
            z &= masks[j]
        pay = min(weights[j] for j in clique)
        total += pay
        for j in clique:
            weights[j] -= pay
            if weights[j]==0:
                avail ^= 1<<j
    assert not any(weights)
    return total

# Every H=12 section queried in turn 3 has thresholds <= 98+2.
# Replay the needed positive-threshold lower products, not their conjectured values.
missing = {0:set()}
for h in (2,4,6,8,10):
    ts,nums,adj,mult = graph(h)
    deg = adj.sum(axis=1,dtype=np.int32)
    cap = []
    for (a,b),z in zip(ts,nums):
        j = a+b
        key = tuple(sorted((2*a,2*b)))
        if j and key not in missing[h-2*j]:
            z = min(z,P(h-2*j,*key))
        cap.append(z)
    stats = Counter()
    unresolved = []
    for q in range(2,101):
        for p in range(2,q+1):
            goal = P(h,p,q)
            wt = [C(p,a)*C(q,b) for a,b in ts]
            if sum(x*y for x,y in zip(wt,nums)) <= goal:
                stats["raw weight"] += 1
                continue
            if sum(x*y for x,y in zip(wt,cap)) <= goal:
                stats["proved section boxes"] += 1
                continue
            n = p+q+h
            if I(n,p)*I(n,q) < (goal+1)*(1<<n):
                stats["Harris-Kleitman"] += 1
                continue
            w = mult @ np.array(wt,np.int64)
            assert int(w.sum()) == sum(x*y for x,y in zip(wt,nums))
            costs = []
            for style in range(3):
                costs.append(cover(adj,deg,w,style))
                if costs[-1] <= goal:
                    stats["integer cover "+str(style)] += 1
                    break
            else:
                unresolved.append((p,q,min(costs),goal))
    missing[h] = {(p,q) for p,q,_,_ in unresolved}
    assert sum(stats.values())+len(unresolved) == 4950
    print("H, profiles, classes:",h,sum(nums),len(adj),
          "certificates:",dict(stats),"unresolved:",unresolved,
          "seconds:",round(monotonic()-start,1),flush=True)

print("All lower product RHS used by the H=12 cuts independently certified:",
      not any(missing.values()))
```
