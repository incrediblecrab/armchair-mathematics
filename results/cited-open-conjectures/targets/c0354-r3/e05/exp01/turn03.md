```python
from math import comb
from itertools import accumulate
from collections import Counter
import numpy as np

U = np.array([[0, *accumulate((w >> h) & 1 for h in range(9))]
              for w in range(512)], dtype=np.int16)
K = np.maximum.reduce([U[:,h,None]+U[None,:,h]-h for h in range(10)])
V = [(a,w,d-a) for d in range(4) for a in range(d+1) for w in range(512)
     if K[w,w] >= max(2*a,2*(int(U[w,9])+d-a)-9)]
a,w,b = np.array(V).T
end = U[w,9]+b
bad = K[w[:,None],w] < np.maximum(a[:,None]+a,end[:,None]+end-9)
def bits(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
G = list(map(bits,bad))
def inds(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit
def S(n,k):
    return sum(comb(n,j) for j in range(k+1))
def product(p,q):
    return 2*max(S(p+2*i,i)*S(q+8-2*i,4-i) for i in range(5))

# Exact MWIS reductions on the conflict graph. All rules are reversible for
# the objective; the simplicial rule banks w(v) and discounts each neighbor
# because at most one neighbor may appear in an independent set.
def reduce_graph(weight,active):
    offset = 0
    stats = Counter()
    while True:
        old = active
        twins = {}
        for v in inds(active):
            key = G[v] & active
            if key in twins:
                weight[twins[key]] += weight[v]
                active ^= 1<<v
                stats['twin'] += 1
            else:
                twins[key] = v
        for v in list(inds(active)):
            if not ((active>>v)&1): continue
            nbr = G[v] & active
            if not nbr:
                offset += weight[v]
                active ^= 1<<v
                stats['isolated'] += 1
                continue
            closed = nbr | (1<<v)
            if any(weight[u]>=weight[v] and not (G[u] & active & ~closed)
                   for u in inds(nbr)):
                active ^= 1<<v
                stats['dominated'] += 1
                continue
            rem = nbr
            while rem:
                t = rem & -rem
                rem ^= t
                if rem & ~G[t.bit_length()-1]: break
            else:
                offset += weight[v]
                active ^= 1<<v
                for u in inds(nbr):
                    weight[u] -= weight[v]
                    if weight[u]<=0: active ^= 1<<u
                stats['simplicial'] += 1
        if active == old: break
    return offset,active,stats

def cover(order,weights):
    if not order: return 0
    ix = np.array(order)
    adj = [bits(r) for r in bad[np.ix_(ix,ix)]]
    ws = [weights[v] for v in order]
    live = (1<<len(ix))-1
    total = 0
    while live:
        cand,cl = live,[]
        while cand:
            v = (cand & -cand).bit_length()-1
            cl.append(v)
            cand &= adj[v]
        cost = min(ws[v] for v in cl)
        for v in cl:
            ws[v] -= cost
            if ws[v]==0: live ^= 1<<v
        total += cost
    return total

jobs = ([(1,q,0) for q in range(1,5)] + [(2,q,0) for q in range(2,9)]
        + [(3,q,0) for q in range(3,11)] + [(4,q,0) for q in (5,6,7)]
        + [(5,7,0),(2,6,2),(2,7,2)])
left = []
print("p q pin | P banked residual_vertices upper_minus_P | reductions",flush=True)
for p,q,k in jobs:
    P = product(p,q)
    ws = [comb(p,e)*comb(q,f) for e,word,f in V]
    active = sum(1<<v for v,x in enumerate(ws) if x)
    pinned = 0
    if k:
        i,t = divmod(k-1,2)
        u = (1<<(2*i+t))-1
        active &= bits(K[w,u] >= np.maximum(a+i,end+int(U[u,9])+4-i-9))
        pinned = comb(p,i)*comb(q,4-i)
    offset,active,stats = reduce_graph(ws,active)
    base = pinned+offset
    ix = list(inds(active))
    deg = {v:(G[v]&active).bit_count() for v in ix}
    rng = np.random.default_rng(411)
    ub = base+sum(ws[v] for v in ix)
    for rep in range(16):
        if ub<=P: break
        noise = dict(zip(ix,rng.integers(0,(1,25,100,300)[rep%4],size=len(ix)).tolist()))
        if rep<8:
            order = sorted(ix,key=lambda v:(deg[v]+noise[v],(-1 if rep<4 else 1)*ws[v],v))
        elif rep<12:
            order = sorted(ix,key=lambda v:(-ws[v],deg[v]+noise[v],v))
        else:
            order = sorted(ix,key=lambda v:((deg[v]+noise[v])*1024//ws[v],v))
        ub = min(ub,base+cover(order,ws))
    print(p,q,k,"|",P,base,len(ix),ub-P,"|",dict(stats),flush=True)
    if ub>P: left.append((p,q,k))
print("unresolved by reduction and weighted covers:",left)
```
