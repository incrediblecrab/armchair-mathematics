```python
import itertools as it
import os
import numpy as np
from pysat.solvers import Solver

M = np.arange(128)
T = (M & ~12) | ((M & 4) << 1) | ((M & 8) >> 1)
X,Y,Z = np.ogrid[:128,:128,:128]
edges = list(it.combinations(range(4),2))
def ei(i,j):
    return edges.index(tuple(sorted((i,j))))

def rel(a,b,c,d):
    ac,ad,bc,bd = a==c,a==d,b==c,b==d
    return np.select([ac&bd,ad&bc,ac,ad,bc,bd],[5,6,1,2,3,4],0)

def partitions(n, ends, t):
    a = np.array([[0,1]],np.uint8)
    for k in range(2,2*n):
        bound = a.max(1)+1
        parts = []
        for v in range(min(t,k+1)):
            ok = bound>=v
            if k%2: ok &= a[:,-1]!=v
            if k in ends: ok &= (a[:,-1]!=a[:,-3]) | (v!=a[:,-2])
            p = a[ok]
            if len(p): parts.append(np.column_stack((p,np.full(len(p),v,np.uint8))))
        a = np.concatenate(parts)
    return a
def bit(a,i,j):
    return np.uint32(1)<<rel(*a[:,2*i:2*i+2].T,*a[:,2*j:2*j+2].T).astype(np.uint32)
def unpack(tab):
    buf=b"".join(v.to_bytes(16,"little") for row in tab for v in row)
    return np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128).astype(bool)

def face(t,mixed):
    old=f"/tmp/four_clique_by_order_6j0uhi01/face{t}.npy"
    if os.path.isfile(old):
        return np.unpackbits(np.load(old)).reshape(128,128,128).astype(bool)
    a=partitions(6,{3,7,11},t)
    def link(i,j):
        p=bit(a,i+1,j); n=bit(a,i,j)|bit(a,i,j+1)|bit(a,i+1,j+1)
        return 128*p+n,(p&n)==0
    u,g=link(0,2); v,h=link(2,4)
    w=bit(a,0,4)|bit(a,0,5)|bit(a,1,4)|bit(a,1,5)
    keys=np.unique(((u.astype(np.uint64)<<21)|(v.astype(np.uint64)<<7)|w)[g&h])
    avoid=[sum(1<<int(m) for m in M[(M&n)==0]) for n in range(128)]
    by={}
    for q in keys.tolist():
        ab,bc,ac=q>>21,(q>>7)&16383,q&127
        d=by.setdefault(ab,{}); d[bc]=d.get(bc,0)|avoid[ac]
    from functools import lru_cache
    @lru_cache(None)
    def matching(k):
        p,n=divmod(k,128)
        return M[((M&p)!=0)&((M&n)==0)].tolist()
    tab=[[0]*128 for _ in M]
    for ab,d in by.items():
        mid=[0]*128
        for bc,s in d.items():
            for j in matching(bc): mid[j]|=s
        for i in matching(ab): tab[i]=[x|y for x,y in zip(tab[i],mid)]
    path=unpack(tab)
    tri=mixed & ~(path[X,Z,Y]|path[T[X],Y,Z]|path[Y,T[Z],X])
    a=partitions(5,{5,9},t)
    ab=bit(a,0,1)|bit(a,0,2); ac=bit(a,0,3)|bit(a,0,4)
    p=bit(a,1,3)|bit(a,2,4); n=bit(a,1,4)|bit(a,2,3)
    keys=np.unique(((ab<<21)|(ac<<14)|(p<<7)|n)[(p&n)==0])
    tab=[[0]*128 for _ in M]; zz={}
    for q in keys.tolist():
        f,h,p,n=q>>21,(q>>14)&127,(q>>7)&127,q&127
        if (p,n) not in zz:
            zz[p,n]=sum(1<<int(m) for m in M[((M&p)==p)&((M&n)==0)])
        tab[127^f][127^h] |= zz[p,n]
    for b in (1,2,4,8,16,32,64):
        for i in range(128):
            if not i&b: tab[i]=[x|y for x,y in zip(tab[i],tab[i|b])]
        for row in tab:
            for i in range(128):
                if not i&b: row[i]|=row[i|b]
    c4=unpack(tab)
    return tri & c4 & c4[T[X],Z,Y] & c4[T[Y],T[Z],X]

def stars(t,valid):
    pairs=np.array(list(it.permutations(range(t),2)))
    n=len(pairs); full=(1<<n)-1
    a,b=pairs.T
    types=rel(a[:,None],b[:,None],a[None,:],b[None,:])
    # F[m,y] is the bitset of target-clique neighbors of source vertex y.
    F=(((M[:,None,None]>>types)&1) @ (1<<np.arange(n))).astype(np.int32)
    cov=np.zeros((1<<n,128,128),bool)
    i,j=np.ogrid[:128,:128]
    for y,z in it.product(range(n),repeat=2):
        cov[F[:,y,None]|F[None,:,z],i,j]=1
    for k in range(n):
        block=1<<k
        view=cov.reshape(-1,2,block,128,128)
        view[:,0] |= view[:,1]
    # cov[S,B,C]: one vertex from each of the two source cliques, with
    # incident masks B,C, can jointly dominate S inside the target clique.
    nondom=~cov[full^F[:,0]]
    private=~cov[F[:,0]]
    survives=np.zeros_like(nondom)
    for A in M[valid]:
        # Cop x is fixed at target vertex 0. Robber starts in source A.
        # Move x to z in A; other cops reposition inside their own cliques.
        # The only possibly safe replies are back into the vacated target.
        zs=[z for z in range(n) if F[A,z]&1]
        assert zs
        for r in range(n):
            if F[A,r]&1: continue
            diffs=list({int(F[A,r]&~F[A,z]) for z in zs})
            survives[A] |= ~np.any(cov[diffs],axis=0)
    mixed=valid[X]&valid[Y]&valid[Z]
    nd=mixed & nondom
    weak=nd & private & private.swapaxes(0,1) & private.swapaxes(0,2)
    strong=nd & survives & survives.swapaxes(0,1) & survives.swapaxes(0,2)
    assert not np.any(strong & ~weak)
    assert np.array_equal(nd,nd.swapaxes(0,1))
    return nd,weak,strong

def solve(face,star):
    if not star.any() or not face.any(): return "UNSAT (empty local relation)"
    with Solver(name="g4") as sol:
        top=42
        def put(table,indices):
            nonlocal top
            ids=table.ravel().astype(np.int32)
            for var in reversed([7*e+b+1 for e in indices for b in range(6,-1,-1)]):
                lo,hi=ids[::2],ids[1::2]
                diff=lo!=hi
                pairs,inv=np.unique((lo[diff].astype(np.int64)<<32)|hi[diff],return_inverse=True)
                ns=np.arange(top+2,top+2+len(pairs),dtype=np.int32); top+=len(pairs)
                for node,pair in zip(ns.tolist(),pairs.tolist()):
                    for child,g in [(pair>>32,var),(pair&0xffffffff,-var)]:
                        if child!=1: sol.add_clause([1-node,g]+([child-1] if child else []))
                ids=lo.copy(); ids[diff]=ns[inv]
            root=int(ids[0])
            if root!=1: sol.add_clause([root-1] if root else [])
        for i,j,k in it.combinations(range(4),3):
            put(face,[ei(i,j),ei(i,k),ei(j,k)])
        for k in range(4):
            others=[i for i in range(4) if i!=k]
            put(star[np.ix_(*[M if i<k else T for i in others])],[ei(i,k) for i in others])
        if not sol.solve(): return "UNSAT"
        s=set(sol.get_model())
        return tuple(sum(1<<b for b in range(7) if 7*e+b+1 in s) for e in range(6))

for t in (3,4):
    actual=126 if t==3 else 127
    valid=((M&~actual)==0)&(M!=0)&(M!=actual)
    mixed=valid[X]&valid[Y]&valid[Z]
    tri=face(t,mixed)
    nd,weak,strong=stars(t,valid)
    assert (tri.sum(),nd.sum())=={3:(20907,13770),4:(196447,326504)}[t]
    print("t",t,"non-dom / private exits / survive coordinated entry:",
          int(nd.sum()),int(weak.sum()),int(strong.sum()),flush=True)
    for name,st in [("private exits",weak),("coordinated entry",strong)]:
        print("t",t,name,"four faces and four stars:",solve(tri,st),flush=True)
```
