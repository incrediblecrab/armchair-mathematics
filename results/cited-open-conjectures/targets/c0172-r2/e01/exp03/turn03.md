```python
from itertools import product, combinations
from functools import reduce
from operator import or_
import numpy as np

# Join two independently chosen slices at their common row. Number a half
# from the middle outward: M advances on the middle row, O on the cap row.
W = [''.join('M' if i in s else 'O' for i in range(6))
     for s in combinations(range(6),3)]
L = [(0,1,2,1),(0,1,2,3)]
R = [(0,1,0,1),(0,1,0,2),(0,1,2,0),(0,1,2,1)]
Q = list(dict.fromkeys(L+R))
def norm(b):
    d = {v:i for i,v in enumerate(dict.fromkeys(b))}
    return tuple(d[v] for v in b)
P = sorted({norm(b) for b in product(range(4),repeat=4)})
Bs = {q:np.array([b for b in product(range(4),repeat=4) if norm(b)==q])
      for q in Q}
N = 64*len(W)
G = np.arange(64)[:,None]
sh = 4*np.arange(4)
sat = np.array([15 if x.bit_count() >= 3 else x for x in range(16)])
good = np.array([all(((z>>k)&15).bit_count()>=3 for k in (0,4,8,12))
                 for z in range(65536)])
cov = np.zeros(N,dtype=np.uint8)
geom = []
for wi,w in enumerate(W):
    i=j=0
    cross=[(0,0)]
    faces=[]
    for t,c in enumerate(w):
        if c=='M':
            faces.append(((0,i),(0,i+1),(1,j)))
            i+=1
        else:
            faces.append(((0,i),(1,j),(1,j+1)))
            j+=1
        cross.append((i,j))
    covered = np.zeros((64,4),dtype=bool)
    for t,f in enumerate(faces):
        for side,k in f:
            if side==0:
                covered[:,k] |= ((np.arange(64)>>t)&1).astype(bool)
    cov[64*wi:64*wi+64] = np.sum(covered<<np.arange(4),axis=1)
    geom.append((cross,faces,covered))
nontrivial = ((cov[:,None]|cov[None,:])!=15)
print("ordered two-slice pairs not fully guarded:",int(nontrivial.sum()),flush=True)

# Left type i has a bitset of compatible (right cap pattern, right type).
result = [0]*(len(L)*N)
def statistics(bits):
    raw = b''.join(x.to_bytes(len(R)*N//8,'little') for x in bits)
    arr = np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder='little')
    arr = arr.reshape(len(L),N,len(R),N)
    rel = sum(arr[i,:,j,:].astype(np.uint16)<<(i+2*j)
              for i in range(len(L)) for j in range(len(R)))
    h=np.bincount(rel[nontrivial],minlength=256)
    print("surviving pair count : frequency",
          {k:sum(int(h[v]) for v in range(256) if v.bit_count()==k)
           for k in range(9) if any(h[v] and v.bit_count()==k for v in range(256))})
    small=min(v.bit_count() for v in np.flatnonzero(h).tolist())
    v=next(int(v) for v in np.flatnonzero(h) if int(v).bit_count()==small)
    a,b=next(zip(*np.nonzero(nontrivial & (rel==v))))
    print("minimum example (left/right words from middle, guard masks, relation):",
          (W[a//64],int(a%64)),(W[b//64],int(b%64)),v,flush=True)
    return rel

for p in [(0,1,2,1)]+[p for p in P if p!=(0,1,2,1)]:
    # Each nibble is a middle vertex's mask: within-row neighbors plus
    # cap-side neighbors; a guarded incident face upgrades it to 15.
    intr=np.array([1<<p[1],(1<<p[0])|(1<<p[2]),
                   (1<<p[1])|(1<<p[3]),1<<p[2]])
    left=[()]*(len(L)*N)
    right={}
    for wi,(cross,faces,covered) in enumerate(geom):
        for q,B in Bs.items():
            n=len(B)
            seen=np.tile(intr,(n,1))
            for i,j in cross:
                seen[:,i] |= 1<<B[:,j]
            rainbow=np.zeros(n,dtype=int)
            for t,f in enumerate(faces):
                x,y,z=[p[k] if side==0 else B[:,k] for side,k in f]
                rainbow |= np.asarray((x!=y)&(x!=z)&(y!=z),dtype=int)<<t
            valid=(rainbow[None,:]&G)==G
            codes=np.sum(np.where(covered[:,None,:],15,sat[seen][None,:,:])<<sh,axis=2)
            for g in range(64):
                t=64*wi+g
                ks=tuple(set(codes[g,valid[g]].tolist()))
                if q in L:
                    left[L.index(q)*N+t]=ks
                if q in R:
                    flag=1<<(R.index(q)*N+t)
                    for k in ks:
                        right[k]=right.get(k,0)|flag
    rk=np.array(list(right),dtype=int)
    flags=list(right.values())
    join={}
    for k in {k for ks in left for k in ks}:
        join[k]=reduce(or_,(flags[j] for j in np.flatnonzero(good[k|rk])),0)
    for i,ks in enumerate(left):
        result[i] |= reduce(or_,(join[k] for k in ks),0)
    if p==(0,1,2,1):
        print("forcing the middle row to ABCB:")
        statistics(result)
print("allowing all 15 middle equality patterns (exact relation):")
statistics(result)
```
