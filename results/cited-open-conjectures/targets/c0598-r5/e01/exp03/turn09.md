```python
import itertools as it
import numpy as np
from collections import defaultdict
from functools import lru_cache

M = np.arange(128)
T = (M & ~12) | ((M & 4) << 1) | ((M & 8) >> 1)

def rel(p,q):
    a,b=p; c,d=q
    if (a,b)==(c,d): return 5
    if (a,b)==(d,c): return 6
    return next((i for i,v in enumerate((a==c,a==d,b==c,b==d),1) if v),0)

def canon(s):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in s)

def star(old_cap,reply_cap):
    old_pairs=list(it.permutations(range(old_cap),2))
    olds={canon((0,1)+p+q) for p,q in it.product(old_pairs,repeat=2)}
    free=np.ones((128,128,128),bool)
    for old in olds:
        sources=list(zip(old[::2],old[1::2]))
        avail=np.zeros((128,128),np.uint8)
        for q in it.permutations(range(min(reply_cap,max(old)+3)),2):
            i,j,k=(rel(p,q) for p in sources)
            avail[127^(1<<i),127^(1<<j)]|=1<<k
        for axis in (0,1):
            u=np.moveaxis(avail,axis,0)
            for bit in (1,2,4,8,16,32,64):
                v=u.reshape(-1,2,bit,128)
                assert np.shares_memory(v,u)
                v[:,0]|=v[:,1]
        free &= (avail[:,:,None] & (127^M).astype(np.uint8))!=0
    actual={2:96,3:126}.get(reply_cap,127)
    proper=((M&~actual)==0)&(M!=0)&(M!=actual)
    opp=actual^M
    return (free & free[opp,:,:] & free[:,opp,:] & free[:,:,opp] &
            proper[:,None,None]&proper[None,:,None]&proper[None,None,:])

for t in (2,3):
    assert not star(t,t).any()
S=star(4,6)  # all t>=4: four labels for the sources, up to two fresh for replies
assert int(S.sum())==4068

# Directly enumerate induced paths on four labels. A face has orientation
# (a,b,c)=(0->1,0->2,1->2); mid[b,c,a] has class 2 in the middle.
V=list(it.permutations(range(4),2)); n=len(V)
B=np.array([[1<<rel(p,q) for q in V] for p in V])
u,v=np.array(list(it.permutations(range(n),2))).T
H=B[u[:,None],u]|B[u[:,None],v]|B[v[:,None],u]|B[v[:,None],v]
req=set()
for j in {rel(V[0],V[k]):k for k in range(1,n)}.values():
    def arm(x,y):
        edge=B[u,x]; chord=B[u,y]|B[v,x]|B[v,y]
        return 128*edge+chord,(edge&chord)==0
    A,ok=arm(0,j); C,ok2=arm(j,0)
    codes=(A.astype(np.int64)[:,None]<<21)|(C[None,:]<<7)|H
    req.update(np.unique(codes[ok[:,None]&ok2]).tolist())
avoids=[sum(1<<int(m) for m in M[(M&h)==0]) for h in range(128)]
@lru_cache(None)
def hit(s):
    p,h=divmod(s,128)
    return M[((M&p)!=0)&((M&h)==0)].tolist()
by=defaultdict(dict)
for s in req:
    a,b,h=s>>21,(s>>7)&16383,s&127
    by[a][b]=by[a].get(b,0)|avoids[h]
tab=[[0]*128 for _ in M]
for a,choices in by.items():
    row=[0]*128
    for b,h in choices.items():
        for j in hit(b): row[j]|=h
    for i in hit(a): tab[i]=[x|y for x,y in zip(tab[i],row)]
buf=b"".join(v.to_bytes(16,"little") for row in tab for v in row)
mid=np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128)
a,b,c=np.ogrid[:128,:128,:128]
F=~(mid[b,c,a]|mid[a,T[c],b]|mid[T[a],T[b],c]).astype(bool)
F &= (a!=0)&(b!=0)&(c!=0)&(a!=127)&(b!=127)&(c!=127)
assert int(F.sum())==450116

# Try to shorten the exclusion certificate: in a genuine four-clique graph,
# two masks coming into the same clique must co-occur both on a face and on
# a star. Alternate these necessary support tests, without solving any SAT.
print("initial: faces",int(F.sum()),"stars",int(S.sum()),flush=True)
for step in range(1,21):
    before=int(F.sum()),int(S.sum())
    P=S.any(2)
    assert np.array_equal(P,P.T)
    F &= P[T[a],T[b]] & P[a,T[c]] & P[b,c]
    Q=F.any(0)
    assert np.array_equal(Q,Q.T)
    S &= Q[a,b] & Q[a,c] & Q[b,c]
    after=int(F.sum()),int(S.sum())
    print("round",step,"star-supported incoming pairs",int(P.sum()),
          "faces",after[0],"face-supported incoming pairs",int(Q.sum()),
          "stars",after[1],flush=True)
    if 0 in after or before==after: break
if F.any() and S.any():
    active=S.any(axis=(1,2)); active &= active[T]
    corner=np.zeros((128,128),bool)
    for m in np.flatnonzero(active):
        j,k=np.nonzero(S[m]&active[:,None]&active[None,:])
        if len(j): corner[m]=F[:,j,k].any(1)&active
    D=corner & corner[T]
    print("remaining corners / directed opposite pairs / reciprocal pairs:",
          *map(int,(corner.sum(),D.sum(),(D&D.T).sum())),flush=True)
    assert not (D&D.T).any()
```
