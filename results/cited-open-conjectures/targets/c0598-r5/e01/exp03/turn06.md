```python
import itertools as it
import os
from functools import lru_cache
import numpy as np

M = np.arange(128)
T = (M & ~12) | ((M & 4) << 1) | ((M & 8) >> 1)

def partitions(n, ends, limit):
    rows = np.array([[0,1]], np.uint8)
    for k in range(2, 2*n):
        bound = rows.max(1)+1
        parts = []
        for v in range(min(limit,k+1)):
            ok = bound >= v
            if k%2: ok &= rows[:,-1] != v
            if k in ends: ok &= (rows[:,-1]!=rows[:,-3]) | (v!=rows[:,-2])
            p = rows[ok]
            if len(p):
                parts.append(np.column_stack((p,np.full(len(p),v,np.uint8))))
        rows = np.concatenate(parts)
    return rows

def relation(a,b,c,d):
    return np.select([(a==c)&(b==d),(a==d)&(b==c),a==c,a==d,b==c,b==d],
                     [5,6,1,2,3,4],0)

@lru_cache(None)
def path_keys():
    a=partitions(6,{3,7,11},7)
    def bit(i,j):
        return np.uint32(1)<<relation(*a[:,2*i:2*i+2].T,*a[:,2*j:2*j+2].T).astype(np.uint32)
    def link(i,j):
        p=bit(i+1,j); n=bit(i,j)|bit(i,j+1)|bit(i+1,j+1)
        return p*128+n,(p&n)==0
    u,g=link(0,2); v,h=link(2,4)
    w=bit(0,4)|bit(0,5)|bit(1,4)|bit(1,5)
    return ((u.astype(np.uint64)<<21)|(v.astype(np.uint64)<<7)|w)[g&h],(a.max(1)+1)[g&h]

def path_face(t):
    old=f"/tmp/four_clique_masks_sa_bp5gy/tri{t}.npy"
    if os.path.isfile(old):
        return np.unpackbits(np.load(old)).reshape(128,128,128).astype(bool)
    keys,used=path_keys()
    avoid=[sum(1<<int(m) for m in M[(M&n)==0]) for n in range(128)]
    by={}
    for q in np.unique(keys[used<=t]).tolist():
        p,r,n=q>>21,(q>>7)&16383,q&127
        d=by.setdefault(p,{})
        d[r]=d.get(r,0)|avoid[n]
    @lru_cache(None)
    def hits(q):
        p,n=divmod(q,128)
        return M[((M&p)!=0)&((M&n)==0)].tolist()
    tab=[[0]*128 for _ in M]
    for p,d in by.items():
        mid=[0]*128
        for r,s in d.items():
            for j in hits(r): mid[j]|=s
        for i in hits(p): tab[i]=[x|y for x,y in zip(tab[i],mid)]
    buf=b"".join(v.to_bytes(16,"little") for row in tab for v in row)
    path=np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128)
    x,y,z=np.ogrid[:128,:128,:128]
    return ~(path[x,z,y]|path[T[x],y,z]|path[y,T[z],x]).astype(bool)

def nondomination(t, mixed):
    old=f"/tmp/four_clique_by_order_6j0uhi01/star{t}.npy"
    if os.path.isfile(old):
        tab=np.unpackbits(np.load(old)).reshape(128,128,128).astype(bool)
        return tab & mixed
    # t=7 denotes the necessary upper envelope for all t>=7.
    limit=8 if t==7 else t
    tab=np.ones((128,128,128),bool)
    for row in partitions(3,set(),limit):
        s=int(row.max())+1
        c,d=np.array(list(it.permutations(range(min(limit,s+2)),2))).T
        types=np.unique(np.array([relation(i,j,c,d) for i,j in row.reshape(3,2)]).T,axis=0)
        q=np.zeros_like(tab)
        for i,j,k in types.tolist():
            q[127^(1<<i),127^(1<<j),127^(1<<k)]=True
        for axis in range(3):
            u=np.moveaxis(q,axis,0)
            for b in (1,2,4,8,16,32,64):
                v=u.reshape(128//(2*b),2,b,128,128)
                assert np.shares_memory(v,q)
                v[:,0] |= v[:,1]
        tab &= q
    return tab & mixed

# Direct four-cycle join, independent of the SAT/BDD encoding.
# Fix opposite masks a=M01 and f=M23. Remaining variables in cyclic
# order are b=M02, c=M03, e=M13, d=M12. Each side of this cycle gets
# exactly two restrictions: one three-clique path face and one cop star.
def join(face,S):
    L0=np.ascontiguousarray(S[np.ix_(T,T,T)])
    R0=np.ascontiguousarray(S[np.ix_(M,T,T)])
    F2=np.ascontiguousarray(face.transpose(2,0,1))
    S2=np.ascontiguousarray(S.transpose(2,0,1))
    eligible=np.flatnonzero(S.any(axis=(1,2))).tolist()
    live_pairs=0
    support_pairs=0
    for a in range(128):
        if not (L0[a].any() and R0[a].any() and face[a].any()): continue
        for f in eligible:
            L=L0[a]&F2[f]              # b,c
            if not L.any(): continue
            R=R0[a]&F2[f]              # d,e
            if not R.any(): continue
            P=face[a]&S2[T[f]]         # b,d
            if not P.any(): continue
            Q=face[a]&S2[f]            # c,e
            if not Q.any(): continue
            live_pairs+=1
            bs=L.any(1)&P.any(1); cs=L.any(0)&Q.any(1)
            ds=P.any(0)&R.any(1); es=Q.any(0)&R.any(0)
            if not (bs.any() and cs.any() and ds.any() and es.any()): continue
            support_pairs+=1
            for b in np.flatnonzero(bs):
                cands_c=L[b]&cs; cands_d=P[b]&ds
                if not (cands_c.any() and cands_d.any()): continue
                ends=Q[cands_c].any(0)&R[cands_d].any(0)&es
                if ends.any():
                    e=int(np.flatnonzero(ends)[0])
                    c=int(np.flatnonzero(cands_c&Q[:,e])[0])
                    d=int(np.flatnonzero(cands_d&R[:,e])[0])
                    assert face[a,b,d] and face[a,c,e] and face[b,c,f] and face[d,e,f]
                    assert S[T[a],T[b],T[c]] and S[a,T[d],T[e]] and S[b,d,T[f]] and S[c,e,f]
                    return (a,int(b),c,d,e,f),live_pairs,support_pairs
    return None,live_pairs,support_pairs

for t in (2,3,4,5,6,7):
    actual={2:96,3:126}.get(t,127)
    valid=((M & ~actual)==0)&(M!=0)&(M!=actual)
    mixed=valid[:,None,None]&valid[None,:,None]&valid[None,None,:]
    face=path_face(t)&mixed
    nd=nondomination(t,mixed)
    # Complementing A in the non-domination test requires a target vertex
    # adjacent to the specified source in A and nonadjacent to both other cops.
    # This is necessary: one cop enters A while the other two can reposition
    # inside their cliques after seeing the robber, covering all such exits
    # if this condition fails. A is nonempty and the mask is vertex-transitive.
    comp=M^actual
    weak=nd & nd[comp,:,:] & nd[:,comp,:] & nd[:,:,comp]
    if t in (3,4): assert weak.sum()=={3:0,4:984}[t]
    print("t",t if t<7 else ">=7","path faces",int(face.sum()),
          "non-dom stars",int(nd.sum()),"private-exit stars",int(weak.sum()),flush=True)
    obj,n1,n2=join(face,weak)
    print("path faces + private-exit stars ONLY:",obj if obj is not None else "UNSAT",
          "opposite-mask pairs with four nonempty sides / common supports:",n1,n2,flush=True)
```
