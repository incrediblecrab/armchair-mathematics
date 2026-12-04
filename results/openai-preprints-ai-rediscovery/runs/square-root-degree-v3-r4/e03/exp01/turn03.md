```python
import numpy as np
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction as F

# A potential degree-three counterexample reduces to at most six variables:
# retain its nonzero singletons, then choose a restriction of the other bits
# with at least the original signed weighted objective. The cubic singleton
# bound is 3/2 and each nonzero coefficient has magnitude at least 1/4.
# Up to five variables are covered by the six-bit antipodal catalogue (odd
# extension with weight zero). Thus only six singleton magnitudes 1/4 remain.
def fw(W):
    W=W.copy()
    d=1
    while d<W.shape[1]:
        t=W.reshape(len(W),-1,2*d)
        a,b=t[:,:,:d].copy(),t[:,:,d:].copy()
        t[:,:,:d],t[:,:,d:]=a+b,a-b
        d*=2
    return W
W4=fw((1-2*((np.arange(65536)[:,None]>>np.arange(16))&1)).astype(np.int8))
G=defaultdict(list)
tri4=[7,11,13,14]
for u in np.flatnonzero(W4[:,15]==0):
    G[W4[u,tri4].tobytes()].append(int(u))
print('five-bit cubics including constants',sum(len(g)**2 for g in G.values()),flush=True)
rows=[]; masks=[]
for group in G.values():
    g=np.array(group)
    l,r=np.repeat(g,len(g)),np.tile(g,len(g))
    rows.append(np.column_stack((W4[l]+W4[r],W4[l]-W4[r])))
    masks.append(l+(r<<16))
W=np.concatenate(rows); mask=np.concatenate(masks)
del rows,masks
tri=[s for s in range(32) if s.bit_count()==3]
sing=[1,2,4,8,16]
# A sixth-input split A,B is cubic iff their cubic parts agree.  Orient every
# singleton positive by flipping cube coordinates. Then A0-B0=16, Ai+Bi=16.
keys=W[:,tri+[0]+sing].copy()
D=defaultdict(list)
for j,row in enumerate(keys):
    D[row.tobytes()].append(j)
keys[:,len(tri)]-=16
keys[:,len(tri)+1:]=16-keys[:,len(tri)+1:]
supports=Counter(); ex={}
for i,row in enumerate(keys):
    for j in D.get(row.tobytes(),()):
        v=np.r_[W[i]+W[j],W[i]-W[j]]
        assert (v[[1,2,4,8,16,32]]==16).all()
        supp=tuple(map(int,np.flatnonzero(v)[1:] if v[0] else np.flatnonzero(v)))
        assert all(t.bit_count()<=3 for t in supp)
        supports[supp]+=1
        ex[supp]=hex(int(mask[i])+(int(mask[j])<<32))
print('oriented six-singleton gates',sum(supports.values()),'supports',len(supports),flush=True)
hist=Counter(); worst={}; hard=[]
for supp,mult in supports.items():
    M=tuple(s for s in supp if not any(s!=t and s&t==s for t in supp))
    def score(sets):
        k=len(sets)
        ns=[sum((t>>i)&1 for t in sets) for i in range(6)]
        return sum(F(k,16*c) for c in ns) if min(ns)>0 else F(100)
    z=score(M); tag='uniform'
    if z>1:
        z=min(score((a,b)) for a,b in combinations(M,2)); tag='pair'
    if z>1:
        z=min(score(ts) for ts in combinations(M,3)); tag='three'
    if z>1:
        hard.append((z,M,ex[supp]))
    hist[tag]+=mult
    if tag not in worst or z>worst[tag][0]:
        worst[tag]=(z,M,ex[supp])
print('certified by shortcut',hist,'worst certificate',worst,'unresolved',len(hard),hard[:1])
```
