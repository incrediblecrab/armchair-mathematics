```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Split the octahedron at its equatorial square. Each apex must match all
# four of its faces simultaneously; the two apices must match the SAME
# equatorial coloring. Test this for every tight metric, at k=3 and k=4.
def test(k):
    q = 2*k+1
    D = range(1,k+2)
    E = list(combinations(range(4),2))
    F = list(combinations(range(4),3))
    rim = [(0,1),(1,2),(2,3),(0,3)]
    def metric(a,b,c):
        return 2*max(a,b,c) <= a+b+c <= q+2
    tri = {t for t in product(D,repeat=3) if metric(*t)}
    def face_types(d):
        return [tuple(d[E.index(e)] for e in combinations(f,2)) for f in F]
    four = {d:face_types(d) for d in product(D,repeat=6)}
    four = {d:ts for d,ts in four.items() if all(t in tri for t in ts)}

    # Enumerate ordered color tuples up to palette permutation by splitting
    # each membership-mask cell into symbols inside/outside the next color.
    H = [(q,)]
    for n in range(4):
        J = []
        for h in H:
            for tail in product(*(range(v+1) for v in h[1:])):
                x = (k-sum(tail),)+tail
                if 0 <= x[0] <= h[0]:
                    J.append(tuple(a-b for a,b in zip(h,x))+x)
        H = J
        if n==2: R = H
    def actual(h,n):
        cols = [i for i,z in enumerate(h) for _ in range(z)]
        return tuple(sum(1<<j for j,s in enumerate(cols) if (s>>v)&1)
                     for v in range(n))
    R = [actual(h,3) for h in R]
    Q = [actual(h,4) for h in H]
    def key(a,b,c):
        return (k-(a&b).bit_count(),k-(a&c).bit_count(),
                k-(b&c).bit_count(),(a&b&c).bit_count())
    ix = {key(*r):i for i,r in enumerate(R)}
    assert len(ix)==len(R)
    T = {t:sum(1<<i for z,i in ix.items()
               if all(d-1<=j<=d for j,d in zip(z,t))) for t in tri}
    L = [[0]*len(R) for f in F]
    for j,r in enumerate(Q):
        for row,f in zip(L,F):
            row[ix[key(*(r[v] for v in f))]] |= 1<<j
    while True:
        U = T.copy()
        Z = [{t:sum(b for i,b in enumerate(row) if m>>i&1)
              for t,m in T.items()} for row in L]
        for ts in four.values():
            m = Z[0][ts[0]] & Z[1][ts[1]] & Z[2][ts[2]] & Z[3][ts[3]]
            for t,row in zip(ts,L):
                U[t] &= sum(1<<i for i,b in enumerate(row) if m&b)
        if U==T: break
        T = U
    assert all(T.values())

    # table[e][t][equator orbit] is a bitset of ACTUAL apex colors.
    A = np.array(Q,dtype=np.uint16)
    C = np.array([sum(1<<i for i in c) for c in combinations(range(q),k)],
                 dtype=np.uint16)[None,:]
    pc = np.array([i.bit_count() for i in range(1<<q)],dtype=np.int16)
    lookup = np.full((k+1,)*4,-1,dtype=np.int16)
    for z,i in ix.items(): lookup[z]=i
    table = []
    for a,b in rim:
        u,v=A[:,a,None],A[:,b,None]
        idx=lookup[k-pc[u&v],k-pc[u&C],k-pc[v&C],pc[u&v&C]]
        assert idx.min()>=0
        table.append({t:np.packbits(
            np.array([bool(m>>i&1) for i in range(len(R))])[idx],axis=1)
            for t,m in T.items()})

    perms = {tuple((s+h*i)%4 for i in range(4)) for s in range(4) for h in (-1,1)}
    sym = [tuple(E.index(tuple(sorted((p[i],p[j])))) for i,j in E) for p in perms]
    def images(d):
        return {tuple(d[i] for i in p) for p in sym}
    stars = list(product(D,repeat=4))
    nclasses=nprofiles=nrawdisjoint=nempty=nmetrics=0
    worst=None
    common_hist=Counter()
    for d in four:
        imgs=images(d)
        if d!=min(imgs): continue
        nclasses+=1
        V=[s for s in stars if all(metric(b,s[i],s[j]) for b,(i,j) in zip(d,E))]
        masks=[]
        for s in V:
            z=[tab[d[E.index((i,j))],s[i],s[j]] for (i,j),tab in zip(rim,table)]
            ok=np.any(z[0]&z[1]&z[2]&z[3],axis=1)
            masks.append(int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little"))
        nprofiles+=len(V)
        common=(1<<len(Q))-1
        for m in masks: common &= m
        common_hist[common.bit_count()]+=1

        # The opposite-apex distance can be any integer in [lo,hi].
        a=np.array(V,dtype=np.int16)
        lo=np.maximum(1,np.abs(a[:,None,:]-a[None,:,:]).max(axis=2))
        sums=a[:,None,:]+a[None,:,:]
        hi=np.minimum(k+1,np.minimum(sums,q+2-sums).min(axis=2))
        nmetrics+=len(imgs)*int(np.maximum(hi-lo+1,0).sum())
        if not common:
            for i,m in enumerate(masks):
                for j in range(i+1):
                    if m&masks[j]: continue
                    nrawdisjoint+=1
                    if lo[i,j]<=hi[i,j]:
                        nempty+=1
                        if worst is None: worst=(d,V[i],V[j],int(lo[i,j]))
    print("k",k,"equator metric classes",nclasses,"single-apex profiles",nprofiles,
          "labeled complete six-point metrics",nmetrics,flush=True)
    print("equators with a coloring working for every apex",nclasses-common_hist[0],
          "of",nclasses,"minimum common orbits",min(common_hist),
          "disjoint apex-profile pairs before/after metric filter",
          nrawdisjoint,nempty,"first failure",worst,flush=True)

for k in (3,4):
    test(k)
```
