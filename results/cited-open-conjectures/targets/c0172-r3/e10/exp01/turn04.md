```python
from itertools import permutations, product
from collections import deque, Counter
import numpy as np

# Excursions at a cut vertex h: leave h for a new core vertex, take
# a word of A (advance on the core) and B (advance on the rim), then
# return to h. Keep both the old rim-neighborhood mask and all colors
# supplied to h; these are the two interfaces for nesting excursions.
bits = [1<<i for i in range(4)]
cap = lambda x: 15 if x.bit_count() >= 3 else x
masks = [m for m in range(1,16) if cap(m)==m]
S = [(a,b,m,n) for a,b in product(range(4),repeat=2)
     for m in masks if m&bits[b] for n in masks if n&bits[a]]
I = {s:i for i,s in enumerate(S)}
P = list(permutations(range(4)))
P0 = [p for p in P if p[0]==0]
pm = {p:[sum(bits[p[j]] for j in range(4) if m&bits[j]) for m in range(16)] for p in P}
def tri(t,p):
    b,n,x=t
    return p[b],pm[p][n],p[x]
triples=sorted({min(tri((b,n,x),p) for p in P0)
                for b in range(4) for n in masks if n&1 for x in range(4)})
dt = next(d for k,d in [(8,np.uint8),(16,np.uint16),(32,np.uint32),(64,np.uint64)] if len(triples)<=k)
weak = [[I[a,b,l,k] for l in masks if l&bits[b] and l&m==l
                     for k in masks if k&bits[a] and k&n==k] for a,b,m,n in S]
def arcs(pairs):
    pred=[set() for _ in S]
    for i,j in pairs:
        for t in weak[j]: pred[t].add(i)
    dest=[i for i,ls in enumerate(pred) if ls]
    return np.array(dest), np.array([j for i in dest for j in sorted(pred[i])]), np.cumsum([0]+[len(pred[i]) for i in dest[:-1]])
def advance(v,op):
    ds,src,off=op
    out=np.zeros(len(S),dt)
    out[ds]=np.bitwise_or.reduceat(v[src],off)
    return out
base=[[],[]]
for i,(a,b,m,n) in enumerate(S):
    for x in range(4):
        if cap(m|bits[x])==15:
            base[0].append((i,I[x,b,bits[a]|bits[b],cap(n|bits[x])]))
        if cap(n|bits[x])==15:
            base[1].append((i,I[a,x,cap(m|bits[x]),bits[a]|bits[b]]))
ops=list(map(arcs,base))
origin=np.zeros(len(S),dt)
for j,(b,n,x) in enumerate(triples):
    for i in weak[I[x,b,1|bits[b],cap(n|bits[x])]]:
        origin[i] |= dt(1<<j)

# Store downward-closed reachable masks. If one profile contains
# another, the smaller suffices for proving existence in all contexts.
def key(v): return int.from_bytes(v.tobytes(),"little")
def insert(bucket,k,data):
    if any((e&k)==e for e in bucket): return False
    for e in [e for e in bucket if (e&k)==k]: del bucket[e]
    bucket[k]=data
    return True
def bodies(extra):
    buckets=[{} for _ in range(4)]
    o=key(origin)
    buckets[0][o]=(origin,"")
    q=deque([(0,o)])
    count=0
    while q:
        d,k=q.popleft()
        if k not in buckets[d]: continue
        v,w=buckets[d][k]
        count+=1
        for op,c,letter in [(ops[0],0,"A"),(ops[1],1,"B")]+extra:
            u=advance(v,op)
            j=key(u); e=min(3,d+c)
            if insert(buckets[e],j,(u,w+letter)): q.append((e,j))
    print("open antichains by rim advances 0,1,2,3+:",list(map(len,buckets)),
          "expanded",count,flush=True)
    return buckets

inputs=[(b,n) for b in range(4) for n in masks if n&1]
outputs=[(y,m,n) for a,y,m,n in S if a==0]
OI={s:j for j,s in enumerate(outputs)}
# precalculated contribution to the closed profile of each reachable
# (first-child flag, current state); h has color 0 by symmetry.
contr=[]
for j,(b,n,x) in enumerate(triples):
    row=[]
    for a,y,m,k in S:
        ans=0
        if cap(m|1)==15:
            d=cap(bits[b]|bits[x]|bits[a]|bits[y])
            e=cap(k|1)
            for p in P0:
                u=inputs.index((p[b],pm[p][n]))
                for l in masks:
                    if l&bits[p[y]] and l&pm[p][d]==l:
                        for f in masks:
                            if f&1 and f&pm[p][e]==f:
                                ans |= 1<<(u*len(outputs)+OI[p[y],l,f])
        row.append(ans)
    contr.append(row)
def close(v):
    ans=0
    for j,row in enumerate(contr):
        for i in np.flatnonzero(v & dt(1<<j)):
            ans |= row[i]
    return ans
def lobes(buckets):
    E=[{} for _ in range(4)]
    for d in (1,2,3):
        for v,w in buckets[d].values():
            insert(E[d],close(v),w)
    print("minimal closed lobe relations:",
          [[(w,k.bit_count()) for k,w in b.items()] for b in E],flush=True)
    return E
def lift(k):
    # Color-equivariant move at any current core vertex, keeping the
    # already supplied colors m across the visit to the entire lobe.
    pairs=[]
    for i,(a,b,m,n) in enumerate(S):
        p=next(p for p in P if p[a]==0)
        inv=tuple(p.index(j) for j in range(4))
        u=inputs.index((p[b],pm[p][n]))
        row=(k>>(u*len(outputs))) & ((1<<len(outputs))-1)
        while row:
            t=row&-row; row-=t
            y,l,f=outputs[t.bit_length()-1]
            pairs.append((i,I[a,inv[y],cap(m|pm[inv][l]),pm[inv][f]]))
    return arcs(pairs)
print("first-child flag orbits",len(triples),flush=True)
E=lobes(bodies([]))
for depth in range(1,5):
    extra=[(lift(k),d,"["+w+"]") for d,b in enumerate(E) for k,w in b.items()]
    print("nesting round",depth,flush=True)
    F=lobes(bodies(extra))
    if all(b.keys()==f.keys() for b,f in zip(E,F)):
        print("all nesting depths closed",flush=True)
        break
    E=F
```
