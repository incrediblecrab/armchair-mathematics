```python
import numpy as np
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def spaces(d):
    lev=[[(0,)]]
    for k in range(d):
        more={}
        for u in lev[-1]:
            for v in range(1,1<<d):
                if v not in u:
                    a=u+tuple(w^v for w in u)
                    more.setdefault(tuple(sorted(a)),a)
        lev.append(list(more.values()))
    return lev

def lut(image):
    a=np.array([0],np.int32)
    for v in image:
        a=np.r_[a,a|v]
    return a

def compress(u,d):
    mp={v:1<<(j-1) for j,v in enumerate(u) if j}
    return lut([mp.get(v,0) for v in range(1,1<<d)])

fl={}
for d in range(1,5):
    m=np.arange(1<<((1<<d)-1),dtype=np.int32)
    span=np.ones(len(m),bool)
    f=np.zeros((len(m),1<<(d-1)),np.int32)
    f[:,0]=1
    for k in range(1,d):
        for u in spaces(d)[k]:
            idx=compress(u,d)
            f[:,1<<(k-1):1<<k]+=fl[k][idx]
    for u in spaces(d)[d-1]:
        mask=sum(1<<(j-1) for j in u if j)
        span&=(m&~mask)!=0
    f[~span]=0
    fl[d]=f

def orbitreps(perms):
    maps=[lut([1<<j for j in p]) for p in perms]
    m=np.arange(len(maps[0]),dtype=np.int32)
    lab=m.copy()
    while True:
        old=lab.copy()
        for perm in maps:np.minimum(lab,lab[perm],out=lab)
        if np.array_equal(old,lab):return m[m==lab]

ins=orbitreps([[(((v<<1)&15)|(v>>3))-1 for v in range(1,16)],
               [(v^((v>>1)&1))-1 for v in range(1,16)]])
outs=orbitreps([[v^(1<<i) for v in range(16)] for i in range(4)])
W=np.zeros((16,3),np.int32)
for T in [0,1,2,4,5]:
    S=15^T
    for B in range(16):
        if B&S==B:
            W[B,T.bit_count()]+=(-1)**((S^B).bit_count())
score={k:fl[k]@W[1<<(k-1):1<<k] for k in range(1,5)}
n,m=len(ins),len(outs)
g=np.zeros((n,m,3),np.int32)+W[0]
valid=np.ones((n,m),bool)
for k in range(1,5):
    for u in spaces(5)[k]:
        mp={v:1<<(i-1) for i,v in enumerate(u) if i}
        a=lut([mp.get(v,0) for v in range(1,16)])[ins]
        b=lut([mp.get(v,0) for v in range(16,32)])[outs]
        ix=a[:,None]|b
        g+=score[k][ix]
        if k==4:
            mask=sum(1<<(v-1) for v in u if v)
            valid&=((ins&~(mask&32767))[:,None]!=0)|((outs&~(mask>>15))!=0)
a,b,c=g[valid].T.astype(np.int64)
disc=b*b-4*a*c
print("inside/outside, spanning pairs",n,m,len(a))
print("gamma minima",a.min(),b.min(),c.min(),"minimum discriminant",disc.min())
print("full space",g[-1,-1],"worst relative",disc[np.argmin(disc/(b*b))],max(b))
if disc.min()<0:
    i,j=np.argwhere(valid)[np.argmin(disc)]
    print("counterexample",ins[i],outs[j],g[i,j])
```
