```python
import itertools as it
from collections import defaultdict
from functools import lru_cache
import numpy as np

M = np.arange(128)
T = (M & ~12) | ((M & 4) << 1) | ((M & 8) >> 1)

def relation(p,q):
    a,b=p; c,d=q
    if p==q: return 5
    if a==d and b==c: return 6
    if a==c: return 1
    if a==d: return 2
    if b==c: return 3
    if b==d: return 4
    return 0

def canonical(row):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in row)

pairs6=list(it.permutations(range(6),2))
contexts=sorted({canonical((0,1)+p+q) for p,q in it.product(pairs6,repeat=2)})

# old_cap bounds the number of labels the three initial vertices may use.
# reply_cap can intentionally be larger, making the test weaker but uniform in t.
@lru_cache(None)
def star(old_cap,reply_cap,actual):
    good=np.ones((128,128,128),bool)
    for old in contexts:
        s=max(old)+1
        if s>old_cap: continue
        masks=np.zeros((128,128),np.uint8)
        cops=list(zip(old[::2],old[1::2]))
        for r in it.permutations(range(min(reply_cap,s+2)),2):
            i,j,k=(relation(p,r) for p in cops)
            masks[127^(1<<i),127^(1<<j)]|=1<<k
        for axis in (0,1):
            u=np.moveaxis(masks,axis,0)
            for bit in (1,2,4,8,16,32,64):
                v=u.reshape(-1,2,bit,128)
                assert np.shares_memory(v,u)
                v[:,0]|=v[:,1]
        good &= (masks[:,:,None] & (127^M).astype(np.uint8))!=0
    opp=actual^M
    valid=((M&~actual)==0)&(M!=0)&(M!=actual)
    return (good & good[opp,:,:] & good[:,opp,:] & good[:,:,opp]
            & valid[:,None,None] & valid[None,:,None] & valid[None,None,:])

# Independent path calculation using just the 12 concrete vertices per
# clique on four labels. Keep v0=(0,1) and one v1 of each distinct type.
pairs=list(it.permutations(range(4),2)); n=len(pairs)
bits=np.array([[1<<relation(p,q) for q in pairs] for p in pairs])
near,far=np.array(list(it.permutations(range(n),2))).T
H=(bits[near[:,None],near] | bits[near[:,None],far] |
   bits[far[:,None],near] | bits[far[:,None],far])
v0=0
reps={relation(pairs[v0],pairs[j]):j for j in range(1,n)}
requirements=set()
for v1 in reps.values():
    def arm(u,v):
        pos=bits[near,u]; neg=bits[near,v]|bits[far,u]|bits[far,v]
        return 128*pos+neg,(pos&neg)==0
    A,ok=arm(v0,v1); B,ok2=arm(v1,v0)
    codes=(A.astype(np.int64)[:,None]<<21) | (B[None,:]<<7) | H
    requirements.update(np.unique(codes[ok[:,None]&ok2]).tolist())

avoid=[sum(1<<int(i) for i in M[(M&n)==0]) for n in range(128)]
@lru_cache(None)
def matches(q):
    p,n=divmod(q,128)
    return M[((M&p)!=0)&((M&n)==0)].tolist()
by=defaultdict(dict)
for q in requirements:
    a,b,h=q>>21,(q>>7)&16383,q&127
    by[a][b]=by[a].get(b,0)|avoid[h]
tab=[[0]*128 for _ in M]
for a,d in by.items():
    row=[0]*128
    for b,h in d.items():
        for j in matches(b): row[j]|=h
    for i in matches(a): tab[i]=[x|y for x,y in zip(tab[i],row)]
buf=b"".join(v.to_bytes(16,"little") for row in tab for v in row)
mid=np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128).astype(bool)
x,y,z=np.ogrid[:128,:128,:128]
face=~(mid | mid[T[x],T[z],T[y]] | mid[T[y],z,T[x]])
assert face[1:127,1:127,1:127].sum()==450116

def corners(S):
    active=S.any(axis=(1,2))
    active &= active[T]
    B=np.zeros((128,128),bool)
    for a in np.flatnonzero(active):
        j,k=np.nonzero(S[a] & active[:,None] & active[None,:])
        if len(j): B[a]=face[j,k].any(0)&active
    D=B & B[T]
    print("stars / active / corners / directed pairs / reciprocal pairs:",
          *map(int,(S.sum(),active.sum(),B.sum(),D.sum(),(D&D.T).sum())),flush=True)
    return D

for t,actual in [(2,96),(3,126)]:
    print("t",t,"stars",int(star(t,t,actual).sum()),flush=True)
for old in (4,5,6):
    print("unbounded replies, old contexts use at most",old,"labels",flush=True)
    corners(star(old,8,127))
union=star(4,4,127) | star(5,5,127) | star(6,8,127)
print("union covering all t>=4; paths use only four labels",flush=True)
D=corners(union)
assert not (D&D.T).any()
group=defaultdict(list)
for a in M[D.any(1)]:
    group[tuple(np.flatnonzero(D[a]).tolist())].append(int(a))
print("complete directed-pair certificate, grouped as (source list, target list):")
for cols,rows in sorted(group.items(),key=lambda z:z[1]):
    print(rows,list(cols))
```
