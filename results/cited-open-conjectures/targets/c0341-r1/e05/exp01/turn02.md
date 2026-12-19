```python
import os, itertools as it
from collections import Counter
import numpy as np
work = "/tmp/oct_two_seams_v65ssteu"
with np.load(os.path.join(work,"caps.npz")) as f:
    rows = [tuple(map(int,r)) for r in f["rows"]]
    corners = [tuple(map(int,a)) for a in f["corner"]]
def distances(m):
    digs = (m//144,(m//12)%12,m%12)
    return tuple(x for d in digs for x in (2+2*(d//3),3+2*(d%3)))
D = {m:distances(m) for m,s,r,n in rows}
def dominates(a,b):
    m,s,_,_ = a
    v,t,_,_ = b
    return (s&t)==s and all(x>=y for x,y in zip(D[m],D[v]))
front = [i for i,b in enumerate(rows)
         if not any(i!=j and dominates(a,b) for j,a in enumerate(rows))]
assert all(any(dominates(rows[j],b) for j in front) for b in rows)
np.save(os.path.join(work,"front.npy"),front)
print("undominated cap states",len(front),
      "by mask size",sorted(Counter(rows[j][1].bit_count() for j in front).items()))
for j in sorted(front,key=lambda i:rows[i][1].bit_count())[:12]:
    m,s,r,n=rows[j]
    print(j,D[m],hex(s),np.unravel_index(r,(6,)*9))

# Compress central colorings by their twelve overlaps and their two ordered
# corner orbits. Normalize the first face up to a common palette permutation;
# the remaining three terminals still independently take any of the 35 sets.
edges = [(i,j) for i,j in it.combinations(range(6),2) if i%3!=j%3]
faces = [(0,1,5),(0,4,5),(3,4,5)]
colors = [x for x in range(128) if x.bit_count()==3]
pc = np.array([i.bit_count() for i in range(128)],dtype=np.uint8)
def orbitkey(x,y,z):
    return (((pc[x&y].astype(np.int32)*4+pc[x&z])*4+pc[y&z])*4+pc[x&y&z])
orb = np.full(256,255,dtype=np.uint8)
for i,(x,y,z) in enumerate(corners):
    orb[orbitkey(x,y,z)]=i
assert np.count_nonzero(orb!=255)==35
P = list(np.array(list(it.product(colors,repeat=3)),dtype=np.uint8).T)
out=[[] for _ in faces]
for r,A in enumerate(corners):
    V = [np.uint8(x) for x in A]+P
    code=np.zeros(len(P[0]),dtype=np.uint64)
    for i,j in edges:
        code = code*4+pc[V[i]&V[j]]
    for h,(i,j,k) in enumerate(faces):
        q=orb[orbitkey(V[i],V[j],V[k])]
        assert np.all(q<35)
        out[h].append(np.unique((code*35+r)*35+q))
for h,face in enumerate(faces):
    u=np.concatenate(out[h])
    np.save(os.path.join(work,"joint%d.npy"%h),u)
    print("second face",face,"unique (overlaps,orbit1,orbit2)",len(u),
          "distinct orbit pairs",len(np.unique(u%1225)))
print("center edge order",edges)
```
