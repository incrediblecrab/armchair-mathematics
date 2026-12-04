```python
from pathlib import Path
import tempfile, hashlib
from collections import Counter
import numpy as np
from scipy.sparse.csgraph import connected_components
from scipy.sparse import csr_matrix

src = r'''
from math import comb
from functools import cache
import numpy as np

@cache
def ball(p,h):
    return sum(comb(p+2*h,i) for i in range(h+1))
def M(p,q,s=9):
    return (1<<(s%2))*max(ball(p,h)*ball(q,s//2-h) for h in range(s//2+1))

def graph():
    # A vertex is an exact layer, not a row option. Its weight is C(p,i) C(q,j).
    # If two included layers on a single trace force a saturated row, they conflict.
    u = np.arange(512)
    prefix = np.array([[(v>>(9-t)).bit_count() for t in range(10)] for v in range(512)], dtype=np.int16)
    H = np.maximum.reduce([prefix[:,t,None]+prefix[None,:,t]-t for t in range(10)])
    Z = 9-prefix[:,9,None]-prefix[None,:,9]+H
    layers = [(v,i,j) for v in range(512) for i in range(4) for j in range(4-i)
              if 2*i<=H[v,v] and 2*j<=Z[v,v]]
    v,i,j = np.array(layers).T
    G = ((i[:,None]+i>H[v[:,None],v]) | (j[:,None]+j>Z[v[:,None],v]) |
         ((v[:,None]==v) & (np.maximum(i[:,None],i)+np.maximum(j[:,None],j)>3)))
    assert not G.diagonal().any()
    # False twins are mutually compatible and can be selected as one vertex.
    ids = {}
    groups = []
    for h,row in enumerate(np.packbits(G,axis=1)):
        key = row.tobytes()
        if key not in ids:
            ids[key]=len(groups)
            groups.append([])
        groups[ids[key]].append(h)
    reps = np.array([g[0] for g in groups])
    adj = G[np.ix_(reps,reps)]
    basis = [(a,b) for a in range(4) for b in range(4-a)]
    D = np.array([[sum(tuple(layers[h][1:])==ab for h in g) for ab in basis] for g in groups], dtype=np.int64)
    def weight(p,q):
        return D @ np.array([comb(p,a)*comb(q,b) for a,b in basis], dtype=np.int64)
    return adj, layers, groups, D, weight

def cases():
    ij = [(h-j,j) for h in range(4) for j in range(h+1)]
    c = [tuple(comb(v,i) for i in range(4)) for v in range(767)]
    @cache
    def anchor(x,y):
        return tuple(M(x,y) if i+j==0 else M(x+2*i,y+2*j,9-2*(i+j)) for i,j in ij)
    def bound(x,y,p,q):
        cx,cy=c[p-x],c[q-y]
        return sum(b*cx[i]*cy[j] for (i,j),b in zip(ij,anchor(x,y)))
    result=[]
    for p in range(1,767):
        for q in range(1,p+1):
            m=M(p,q)
            if bound(1,1,p,q)<=m: continue
            if all(bound(x,y,p,q)>m for x in range(1,p+1) for y in range(1,q+1) if (x,y)!=(p,q)):
                result.append((p,q))
    return result
'''
# Keep computational artifacts together, without touching unrelated files.
work = Path(tempfile.mkdtemp(prefix="trace9-"))
(work/"trace9.py").write_text(src)
ns = {}
exec(src,ns)
G,layers,groups,D,w = ns["graph"]()
E = int(G.sum()//2)
print("work", str(work), "module_sha256", hashlib.sha256(src.encode()).hexdigest())
print("layers",len(layers),"false-twin classes",len(groups),"conflicts",E,
      "class sizes",Counter(map(len,groups)))
print("degrees",np.percentile(G.sum(1),[0,10,25,50,75,90,100]).tolist())
print("component sizes", sorted(Counter(connected_components(csr_matrix(G),directed=False)[1]).values(),reverse=True)[:20])
pairs = ns["cases"]()
print("pairs",len(pairs),hashlib.sha256("".join(f"{p},{q}\n" for p,q in pairs).encode()).hexdigest())
np.savez_compressed(work/"graph.npz",G=G,D=D,pairs=np.array(pairs))
for p,q in [(2,2),(3,2),(10,7),(27,27),(36,24)]:
    weight=w(p,q)
    print("p,q,M,sum(weights),max(weight)",p,q,ns["M"](p,q),int(weight.sum()),int(weight.max()))
```
