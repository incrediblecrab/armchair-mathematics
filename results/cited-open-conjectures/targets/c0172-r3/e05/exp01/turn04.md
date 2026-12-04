```python
from itertools import product, permutations
from collections import Counter
import numpy as np

def canon(p):
    d = {}
    return tuple(d.setdefault(c,len(d)) for c in p)
pat = sorted(set(map(canon, product(range(4), repeat=4))))
spec = [(61,2),(765,4),(1005,1),(15101,2),(26605,4),(68470315245,1)]
pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
P = []
def local(g,s):
    n = next(n for n in range(4,12) if g < 1<<(n*(n-1)//2))
    order = [(s+i)%4 for i in range(4)]+list(range(4,n))
    adj = [[] for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            if (g>>(j*(j-1)//2+i))&1:
                a,b = order.index(i),order.index(j)
                adj[a].append(b); adj[b].append(a)
    out={}
    priv = np.indices((4,)*(n-4),dtype=np.uint8).reshape((n-4,4**(n-4))).T if n>4 else np.empty((1,0),dtype=np.uint8)
    for p in pat:
        a = np.column_stack((np.tile(p,(len(priv),1)),priv)).astype(np.uint8)
        m = np.stack([np.bitwise_or.reduce(1<<a[:,ne],axis=1) for ne in adj],axis=1)
        good = np.all(pc[m[:,4:]]>=3,axis=1)
        m = m[good,:4]
        m[pc[m]>=3]=15
        out[p] = set(map(tuple,m.tolist()))
    return out
for g,h in spec:
    for s in range(h): P.append(local(g,s))
for p in pat:
    print("".join(map(str,p)),"extending types",format(sum((1<<i) for i,t in enumerate(P) if t[p]),"014b"),
          "types satisfying all four corners locally",format(sum((1<<i) for i,t in enumerate(P) if (15,)*4 in t[p]),"014b"))
print("local record counts per type",[sum(map(len,t.values())) for t in P])
# How many different colorings of the original skeleton already suffice
# at all original vertices, and what combinations of cells can they cover?
cells=[]
for a in range(3):
    b,c = [j for j in range(3) if j!=a]
    for v in range(8):
        if not (v>>a&1): cells.append((v,8+2*b+(v>>b&1),v^(1<<a),8+2*c+(v>>c&1)))
cent = [tuple(j-8 for j in sorted({u for f in cells if v in f for u in f if u>=8})) for v in range(8)]
rings = [tuple(v for v in range(8) if u in cent[v]) for u in range(6)]
samples = np.indices((4,)*8,dtype=np.uint8).reshape(8,-1).T
samples = samples[np.logical_and.reduce([pc[np.bitwise_or.reduce(1<<samples[:,r],axis=1)]>=3 for r in rings])]
centers=[p for p in product(range(4),repeat=6) if p==canon(p) and all(len({p[j] for j in t})==3 for t in cent)]
lut=np.zeros((4,4,4,4),dtype=np.uint16)
for p in product(range(4),repeat=4):
    q=canon(p)
    lut[p]=sum(1<<i for i,t in enumerate(P) if t[q])
for p in centers:
    m=np.stack([lut[samples[:,v],p[x-8],samples[:,z],p[y-8]] for v,x,z,y in cells],axis=1)
    nonzero=np.all(m!=0,axis=1)
    # Number of reduced filling words accepted by an individual witness.
    counts=np.array([i.bit_count() for i in range(1<<14)],dtype=np.uint8)[m]
    vol=np.prod(counts.astype(np.uint64),axis=1)
    volhole=np.prod(counts[:,1:].astype(np.uint64),axis=1)
    print("centers",p,"skeleton-valid",len(samples),"full viable",sum(nonzero).item(),
          "max witness coverage full",int(vol.max()),"of",14**12,
          "hole0",int(volhole.max()),"of",14**11)
```

