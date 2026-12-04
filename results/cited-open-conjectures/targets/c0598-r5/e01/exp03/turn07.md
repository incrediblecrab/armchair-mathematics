```python
import itertools as it
import numpy as np
from functools import lru_cache

M = np.arange(128)
T = (M & ~12) | ((M & 4) << 1) | ((M & 8) >> 1)
def rel(a,b,c,d):
    return np.select([(a==c)&(b==d),(a==d)&(b==c),a==c,a==d,b==c,b==d],
                     [5,6,1,2,3,4],0)

# Independently compute the four required reply patterns 000,100,010,001.
# Mask directions: all three are from the cop/source to the target.
def exit_stars(t):
    actual={2:96,3:126}.get(t,127)
    proper=((M & ~actual)==0)&(M!=0)&(M!=actual)
    nd=np.ones((128,128,128),bool)
    def canon(s):
        d={}
        return tuple(d.setdefault(v,len(d)) for v in s)
    q=list(it.permutations(range(min(t,6)),2))
    olds={canon((0,1)+p+r) for p,r in it.product(q,repeat=2)}
    for old in olds:
        v=max(old)+1
        a,b=np.array(list(it.permutations(range(min(t,v+2)),2))).T
        types=np.unique(np.array([rel(i,j,a,b) for i,j in zip(old[::2],old[1::2])]).T,axis=0)
        avail=np.zeros((128,128),np.uint8)
        for i,j,k in types.tolist():
            avail[127^(1<<i),127^(1<<j)] |= 1<<k
        for axis in (0,1):
            u=np.moveaxis(avail,axis,0)
            for bit in (1,2,4,8,16,32,64):
                view=u.reshape(-1,2,bit,128)
                assert np.shares_memory(view,avail)
                view[:,0] |= view[:,1]
        nd &= (avail[:,:,None] & (127^M).astype(np.uint8))!=0
    opp=actual^M
    return (nd & nd[opp,:,:] & nd[:,opp,:] & nd[:,:,opp] &
            proper[:,None,None]&proper[None,:,None]&proper[None,None,:])

# With three doubled blocks, put the two vertices of the MIDDLE block
# first in the coordinate array. All masks for the two arms point inward.
def descriptor_pool():
    a=np.array([[0,1]],np.uint8)
    for k in range(2,12):
        bound=a.max(1)+1; chunks=[]
        for v in range(min(k+1,7)):
            keep=bound>=v
            if k%2: keep &= a[:,-1]!=v
            if k%4==3: keep &= (a[:,-1]!=a[:,-3]) | (v!=a[:,-2])
            p=a[keep]
            if len(p): chunks.append(np.column_stack((p,np.full(len(p),v,np.uint8))))
        a=np.concatenate(chunks)
    def bit(i,j):
        return np.uint32(1)<<rel(*a[:,2*i:2*i+2].T,*a[:,2*j:2*j+2].T).astype(np.uint32)
    # Path: 2,3,0,1,5,4. The edges 2-3, 0-1, 5-4 are automatic.
    p,q=bit(3,0),bit(5,1)
    n=bit(2,0)|bit(2,1)|bit(3,1)
    m=bit(4,0)|bit(4,1)|bit(5,0)
    h=bit(2,4)|bit(2,5)|bit(3,4)|bit(3,5)
    good=((p&n)==0)&((q&m)==0)
    keys=(((128*p+n).astype(np.uint64)<<21)|((128*q+m)<<7)|h)[good]
    return keys,(a.max(1)+1)[good]

keys,sizes=descriptor_pool()
avoids=[sum(1<<int(i) for i in M[(M&n)==0]) for n in range(128)]
@lru_cache(None)
def hit(q):
    p,n=divmod(q,128)
    return M[((M&p)!=0)&((M&n)==0)].tolist()
def middle_paths(t):
    by={}
    for s in np.unique(keys[sizes<=t]).tolist():
        a,b,h=s>>21,(s>>7)&16383,s&127
        db=by.setdefault(a,{})
        db[b]=db.get(b,0)|avoids[h]
    tab=[[0]*128 for _ in M]
    for a,db in by.items():
        end=[0]*128
        for b,v in db.items():
            for j in hit(b): end[j]|=v
        for i in hit(a): tab[i]=[x|y for x,y in zip(tab[i],end)]
    buf=b"".join(v.to_bytes(16,"little") for row in tab for v in row)
    return np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128).astype(bool)

# A pair of opposite masks (a,f) needs exactly four of these corner
# compatibilities: B[a,f],B[T[a],f],B[f,a],B[T[f],a].
def opposite_test(S,good):
    active=S.any(axis=(1,2))
    active &= active[T]
    B=np.zeros((128,128),bool)
    for a in np.flatnonzero(active):
        j,k=np.nonzero(S[a] & active[:,None] & active[None,:])
        if len(j): B[a]=good[j,k].any(0)&active
    D=B & B[T]
    return tuple(map(int,(active.sum(),B.sum(),D.sum(),(D&D.T).sum())))

x,y,z=np.ogrid[:128,:128,:128]
star={t:exit_stars(8 if t==7 else t) for t in range(2,8)}
assert [int(s.sum()) for s in star.values()]==[0,0,984,3288,3852,3852]
# Also try a single upper envelope across all nonempty star relations.
union=np.logical_or.reduce(list(star.values()))
print("distinct private-exit stars in union:",int(union.sum()),flush=True)
for t in range(4,8):
    mid=middle_paths(t)
    good=~(mid | mid[T[x],T[z],T[y]] | mid[T[y],z,T[x]])
    proper=(M!=0)&(M!=127)
    n=int(good[np.ix_(proper,proper,proper)].sum())
    assert n=={4:450116,5:294800,6:289882,7:289881}[t]
    print("path alphabet",t,"star alphabet",t if t<7 else ">=7",
          "active masks / corners / directed opposite pairs / reciprocal pairs:",
          "middle-only",opposite_test(star[t],~mid),
          "all middles",opposite_test(star[t],good),flush=True)
    print("path alphabet",t,"all-star union:",
          "middle-only",opposite_test(union,~mid),
          "all middles",opposite_test(union,good),flush=True)
```
