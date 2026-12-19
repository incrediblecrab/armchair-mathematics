```python
import itertools as it
import os
import tempfile
import numpy as np
from pysat.solvers import Solver

out = tempfile.mkdtemp(prefix="four_clique_by_order_")
print("directory", out, flush=True)
ts = list(range(2, 8))
M = np.arange(128)
T = (M & ~12) | ((M & 4) << 1) | ((M & 8) >> 1)
X,Y,Z = np.ogrid[:128,:128,:128]
edges = list(it.combinations(range(4),2))
def ei(i,j):
    return edges.index(tuple(sorted((i,j))))

def partitions(n, ends):
    a = np.array([[0,1]],np.uint8)
    for k in range(2,2*n):
        bound = a.max(1)+1
        parts = []
        for v in range(k+1):
            g = bound >= v
            if k%2: g &= a[:,-1]!=v
            if k in ends: g &= (a[:,-1]!=a[:,-3]) | (v!=a[:,-2])
            p = a[g]
            if len(p): parts.append(np.column_stack((p,np.full(len(p),v,np.uint8))))
        a = np.concatenate(parts)
    return a
def rel(a,b,c,d):
    ac,ad,bc,bd = a==c,a==d,b==c,b==d
    return np.select([ac&bd,ad&bc,ac,ad,bc,bd],[5,6,1,2,3,4],0)
def bit(a,i,j):
    return np.uint32(1) << rel(*a[:,2*i:2*i+2].T,*a[:,2*j:2*j+2].T).astype(np.uint32)
def unpack(tab):
    buf=b"".join(int(x).to_bytes(16,"little") for row in tab for x in row)
    return np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128).astype(bool)

# AABBCC path projections. Recover the previous computation if available.
old="/tmp/four_clique_masks_sa_bp5gy"
if not all(os.path.isfile(f"{old}/tri{t}.npy") for t in ts+[12]):
    a=partitions(6,{3,7,11})
    def link(i,j):
        p=bit(a,i+1,j); n=bit(a,i,j)|bit(a,i,j+1)|bit(a,i+1,j+1)
        return 128*p+n,(p&n)==0
    u,g=link(0,2); v,h=link(2,4)
    w=bit(a,0,4)|bit(a,0,5)|bit(a,1,4)|bit(a,1,5)
    keys=((u.astype(np.uint64)<<21)|(v.astype(np.uint64)<<7)|w)[g&h]
    used=(a.max(1)+1)[g&h]
    del a,u,v,w
    avoid=[sum(1<<int(m) for m in M[(M&n)==0]) for n in range(128)]
    from functools import lru_cache
    @lru_cache(None)
    def matching(k):
        p,n=divmod(k,128)
        return M[((M&p)!=0)&((M&n)==0)].tolist()
    old=out
    for t in ts+[12]:
        by={}
        for q in np.unique(keys[used<=t]).tolist():
            ab,bc,ac=q>>21,(q>>7)&16383,q&127
            d=by.setdefault(ab,{}); d[bc]=d.get(bc,0)|avoid[ac]
        tab=[[0]*128 for _ in M]
        for ab,d in by.items():
            mid=[0]*128
            for bc,s in d.items():
                for j in matching(bc): mid[j]|=s
            for i in matching(ab): tab[i]=[x|y for x,y in zip(tab[i],mid)]
        path=unpack(tab)
        tri=~(path[X,Z,Y]|path[T[X],Y,Z]|path[Y,T[Z],X])
        np.save(f"{old}/tri{t}.npy",np.packbits(tri.ravel()))
def gettri(t):
    return np.unpackbits(np.load(f"{old}/tri{t}.npy")).reshape(128,128,128).astype(bool)
assert np.array_equal(gettri(7)[1:127,1:127,1:127],gettri(12)[1:127,1:127,1:127])

# For the last case, use an upper envelope for all t>=7: allow arbitrarily
# many labels for witnesses, but use every three-cop orbit (at most six labels).
a=partitions(5,{5,9})
ab=bit(a,0,1)|bit(a,0,2); ac=bit(a,0,3)|bit(a,0,4)
p=bit(a,1,3)|bit(a,2,4); n=bit(a,1,4)|bit(a,2,3)
g=(p&n)==0
c4keys=((ab<<21)|(ac<<14)|(p<<7)|n)[g]
c4size=(a.max(1)+1)[g]
def private4(limit):
    tab=[[0]*128 for _ in M]
    zz={}
    for q in np.unique(c4keys[c4size<=limit]).tolist():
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
    return unpack(tab)

def nondom(limit):
    star=np.ones((128,128,128),bool)
    for coords in partitions(3,set()):
        b=int(coords.max())+1
        if b>limit: continue
        r,s=np.array(list(it.permutations(range(min(limit,b+2)),2))).T
        types=np.unique(np.array([rel(i,j,r,s) for i,j in coords.reshape(3,2)]).T,axis=0)
        table=np.zeros((128,128,128),bool)
        for i,j,k in types.tolist():
            table[127^(1<<i),127^(1<<j),127^(1<<k)]=1
        for axis in range(3):
            q=np.moveaxis(table,axis,0)
            for bitval in (1,2,4,8,16,32,64):
                v=q.reshape(128//(2*bitval),2,bitval,128,128)
                assert np.shares_memory(v,table)
                v[:,0] |= v[:,1]
        star &= table
    return star

def solve(tri,star):
    with Solver(name="g4") as sol:
        top=42
        def impose(table,indices):
            nonlocal top
            ids=table.ravel().astype(np.int32)
            for var in reversed([7*e+b+1 for e in indices for b in range(6,-1,-1)]):
                lo,hi=ids[::2],ids[1::2]
                diff=lo!=hi
                pairs,inv=np.unique((lo[diff].astype(np.int64)<<32)|hi[diff],return_inverse=True)
                nodes=np.arange(top+2,top+2+len(pairs),dtype=np.int32); top+=len(pairs)
                for node,pair in zip(nodes.tolist(),pairs.tolist()):
                    for child,g in [(pair>>32,var),(pair&0xffffffff,-var)]:
                        if child!=1:
                            sol.add_clause([1-node,g]+([child-1] if child else []))
                ids=lo.copy(); ids[diff]=nodes[inv]
            root=int(ids[0])
            if root!=1: sol.add_clause([root-1] if root else [])
        for i,j,k in it.combinations(range(4),3):
            impose(tri,[ei(i,j),ei(i,k),ei(j,k)])
        for k in range(4):
            others=[i for i in range(4) if i!=k]
            impose(star[np.ix_(*[M if i<k else T for i in others])],[ei(i,k) for i in others])
        if not sol.solve(): return "UNSAT"
        solmodel=set(sol.get_model())
        masks=tuple(sum(1<<b for b in range(7) if 7*e+b+1 in solmodel) for e in range(6))
        for i,j,k in it.combinations(range(4),3):
            assert tri[masks[ei(i,j)],masks[ei(i,k)],masks[ei(j,k)]]
        for k in range(4):
            assert star[tuple(masks[ei(i,k)] if i<k else T[masks[ei(i,k)]] for i in range(4) if i!=k)]
        return masks

for t in ts:
    lim=12 if t==7 else t
    actual={2:96,3:126}.get(t,127)
    # Normalize unattained pattern bits to zero. A constant cross relation
    # cannot contain the 2-by-2 matching required opposite the other cops.
    valid=((M & ~actual)==0)&(M!=0)&(M!=actual)
    mixed=valid[X]&valid[Y]&valid[Z]
    tri=gettri(t)&mixed
    pcount=int(tri.sum())
    c4=private4(lim)
    tri &= c4 & c4[T[X],Z,Y] & c4[T[Y],T[Z],X]
    star=nondom(lim)&mixed
    for name,tab in (("face",tri),("star",star)):
        np.save(f"{out}/{name}{t}.npy",np.packbits(tab.ravel()))
    print("t",t if t<7 else ">=7","proper masks",int(valid.sum()),
          "path-free triangles",pcount,"private-C4 triangles",int(tri.sum()),
          "non-dominating stars",int(star.sum()),"joint result",solve(tri,star),flush=True)
```
