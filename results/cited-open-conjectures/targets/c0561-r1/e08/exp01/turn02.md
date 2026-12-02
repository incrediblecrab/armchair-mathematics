```python
import os, tempfile, itertools, math
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="nine_charge_"))
N = 64
pc = int.bit_count
V = list(range(N))
def mask(xs):
    return sum(1 << x for x in xs)
inc = [mask(y for y in V if (x & y) not in (x,y)) for x in V]
perms = list(itertools.permutations(range(6)))
lut = np.zeros((8,256,len(perms)),dtype=np.uint64)
for j,p in enumerate(perms):
    f = [sum(1<<p[i] for i in range(6) if x>>i&1) for x in V]
    for k in range(8):
        v=[0]
        for x in f[8*k:8*k+8]:
            v += [a | (1<<x) for a in v]
        lut[k,:,j]=v
def canonical(Q):
    Q = np.array(list(Q),dtype=np.uint64)
    ans=set()
    for B in np.array_split(Q,max(1,(len(Q)+255)//256)):
        if not len(B): continue
        T=lut[0,(B&255).astype(int)].copy()
        for k in range(1,8):
            T |= lut[k,((B>>(8*k))&255).astype(int)]
        ans.update(map(int,T.min(axis=1)))
    return ans
reps=[]
level={0}
ALL=(1<<64)-1
while level:
    reps.extend(sorted(level))
    nxt=set()
    for A in level:
        P=ALL
        a=A
        while a:
            b=a&-a
            a-=b
            P &= inc[b.bit_length()-1]
        while P:
            b=P&-P
            P-=b
            nxt.add(A|b)
    level=canonical(nxt)
assert len(reps)==16353
G = np.array(reps,dtype=np.uint64)
down=G.copy()
up=G.copy()
for i in range(6):
    h=np.uint64(mask(x for x in V if x>>i&1))
    d=1<<i
    down|=(down&h)>>d
    up|=(up&~h)<<d
def bitcounts(A):
    return np.unpackbits(A.view(np.uint8).reshape(-1,8),axis=1).sum(axis=1).astype(np.int8)
X=np.array([x for x in V if pc(x)<=3])
shape=(len(G),len(X))
sh=np.ones(shape,dtype=bool)
L=np.full(shape,3,dtype=np.int8)
R=L.copy()
B=np.zeros(shape,dtype=np.int8)
T=B.copy()
for ix,x0 in enumerate(X):
    x=int(x0)
    z=63^x
    B[:,ix]=((up>>x)&1)==0
    T[:,ix]=((down>>z)&1)==0
    for i in range(6):
        if z>>i&1:
            T[:,ix]=np.maximum(T[:,ix],2*(((down>>(z^(1<<i)))&1)==0))
    for tr in V:
        if tr&~x: continue
        m=np.uint64(mask(v for v in V if v&x==tr))
        sh[:,ix] &= (G&m)!=0
        L[:,ix]=np.minimum(L[:,ix],bitcounts(~down&m))
        R[:,ix]=np.minimum(R[:,ix],bitcounts(~up&m))
np.savez_compressed(work/"six.npz",G=G,X=X,sh=sh,L=L,R=R,B=B,T=T,size=bitcounts(G))
print("cache",work)
print("representatives by size",np.bincount(bitcounts(G)).tolist())
print("shattered (G,X) by rank",[int(sh[:,[pc(int(x))==s for x in X]].sum()) for s in range(4)])
print("flags: B=no member below X, T=0/1/2 for complete complement covered/absent/has absent codimension-one subset")
```
