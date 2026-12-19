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
def splits(p,q):
    return [K(p,i)*K(q,6-i) for i in range(7)]

ts = [(a,j-a) for j in range(6) for a in range(j+1)]
word = np.arange(4096,dtype=np.int32)
cnt = np.array([int(x).bit_count() for x in word],np.int8)
peak = np.zeros((4096,4096),np.int8)
for h in range(1,13):
    v = cnt[word & ((1<<h)-1)]
    np.maximum(peak,v[:,None]+v[None,:]-h,out=peak)
pieces = [word[peak.diagonal() >= np.maximum(2*a,2*cnt+2*b-12)] for a,b in ts]
u = np.concatenate(pieces)
ty = np.repeat(np.arange(len(ts)),list(map(len,pieces)))
a,b = np.array(ts,np.int8)[ty].T
k = cnt[u]
lut = {}; reps = []; inv = []
for i,ui in enumerate(u):
    bad = peak[ui,u] < np.maximum(a[i]+a,k[i]+k+b[i]+b-12)
    assert not bad[i]
    key = np.packbits(bad,bitorder="little").tobytes()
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
inv = np.array(inv)
mult = np.zeros((m,len(ts)),np.int64)
np.add.at(mult,(inv,ty),1)
deg = adj.sum(axis=1,dtype=np.int64)
assert (len(u),m,int(deg.sum())) == (14191,9521,2*8719586)
ix = np.arange(m)
inside = []
for j in range(7):
    pre = cnt[u & ((1<<(2*j))-1)]
    included = (a+j <= pre) & (b+k-pre <= 6-j)
    z = np.zeros_like(mult)
    np.add.at(z,(inv[included],ty[included]),1)
    inside.append(z)

def evaluate(p,q,style):
    typw = np.array([C(p,aa)*C(q,bb) for aa,bb in ts],np.int64)
    w = mult @ typw
    vals = splits(p,q)
    chosen = vals.index(max(vals))
    base = inside[chosen] @ typw
    pos = w>0
    if style == 0:
        order = np.lexsort((ix,-w,deg))
    elif style == 1:
        order = np.lexsort((ix,deg,-w))
    elif style == 2:
        localdeg = adj @ pos.astype(np.int32)
        order = np.lexsort((ix,-w,localdeg))
    elif style == 3:
        order = np.lexsort((ix,-w,deg,base==0))
    elif style == 4:
        order = np.lexsort((ix,deg,-w,base==0))
    elif style == 5:
        localdeg = adj @ pos.astype(np.int32)
        order = np.lexsort((ix,-w,localdeg,base==0))
    elif style == 6:
        order = np.lexsort((-ix,-w,deg))
    else:
        rng = np.random.default_rng(style)
        order = np.lexsort((rng.permutation(m),-w,deg))
    v = order[pos[order]]
    A = [int.from_bytes(np.packbits(adj[t,v],bitorder="little").tobytes(),"little") for t in v]
    ww = list(map(int,w[v]))
    avail = (1<<len(v))-1
    total = 0
    while avail:
        z = avail
        clique = []
        while z:
            bit = z & -z
            j = bit.bit_length()-1
            clique.append(j)
            z &= A[j]
        pay = min(ww[j] for j in clique)
        total += pay
        for j in clique:
            ww[j] -= pay
            if ww[j] == 0:
                avail ^= 1<<j
    assert total >= int(base.sum())
    return total

# Turn 4 proved every one of the 3200 box survivors with q>=20.
# Recheck the whole smaller triangle, not just its 78 outstanding entries.
pairs = [(p,q) for q in range(2,20) for p in range(2,q+1)]
goals = {t:max(splits(*t)) for t in pairs}
best = {}
first = {}
for style in range(12):
    todo = [t for t in pairs if best.get(t,goals[t]+1)>goals[t]]
    if not todo or monotonic()-start>247:
        break
    for t in todo:
        if monotonic()-start>262:
            break
        val = evaluate(*t,style)
        best[t] = min(best.get(t,val),val)
        if val<=goals[t]:
            first[t] = style
    rem = [t for t in pairs if best.get(t,goals[t]+1)>goals[t]]
    print("order",style,"unresolved",len(rem),"seconds",round(monotonic()-start,1),
          "first unresolved",rem[:10],flush=True)

print("Certified direct covers by first successful order:",sorted(Counter(first.values()).items()))
print("Examples (pair, exact cover cost, product):",
      [(t,best[t],goals[t]) for t in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4),(5,5),(6,6),(8,9)] if t in best])
print("Outstanding (pair, best cover cost, product):",
      [(t,best.get(t),goals[t]) for t in pairs if best.get(t,goals[t]+1)>goals[t]])
```
