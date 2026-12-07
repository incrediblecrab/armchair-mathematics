```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
import networkx as nx
import numpy as np

# 210, regular red pair with a 12-side W. The disjoint-12 branch
# exposed by a W-edge closed in turn 9. In the other branch every
# W-edge misses at least two columns of T=V(G)\W. Root at a W-edge
# of MINIMUM sum of row misses, chosen before assigning any columns.
R = [0x55295ebbc1a0570, 0x55295ebbc1e0570, 0x55295ebbc1e0470,
     0x24c607cfae1c01f0, 0x5aa8aaafc156780]
P = list(combinations(range(12), 2))
pop = int.bit_count
def f(n):
    return comb(n-4, 2) if n >= 6 else 0

# U and B will be the blue footprints in W of the two missed
# columns z,z'. V=T\{z,z'} is their exposing edge's triangle-free
# common red side. Only the order *inside* a side is ever fixed.
F = np.arange(4096, dtype=np.int32)
inc = ((F[:,None] >> np.arange(12)) & 1).astype(np.int8)
size = inc.sum(axis=1)
for ii,m in enumerate(R):
    G=nx.Graph()
    G.add_nodes_from(range(12))
    G.add_edges_from(q for j,q in enumerate(P) if m>>j&1)
    E=list(G.edges())
    aidx=np.array([a for a,b in E])
    bidx=np.array([b for a,b in E])
    aut=[tuple(g[i] for i in G) for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    deg=np.array([G.degree(i) for i in G])
    w=len(E)
    es=np.sum(inc[:,aidx]*inc[:,bidx],axis=1)
    # Exact density on W+z, over all subsets containing z. A
    # subset of apex blue neighbours is represented by its bitmask.
    allowed=np.full(4096,True)
    for s in range(4096):
        if es[s]+size[s]-f(int(size[s])+1)<size[s]:
            allowed &= size[F&s]<=es[s]+size[s]-f(int(size[s])+1)
    Ds=set()
    for h in range(6):
        if w+6+h<36:continue
        for S in combinations_with_replacement(range(12),h):
            D=[0]*12
            for v in S:D[v]+=1
            L=deg-4+D
            if min(L)<0 or min(L[aidx]+L[bidx])<2:continue
            assert min(L[aidx]+L[bidx])==2
            Ds.add(min(tuple(D[i] for i in g) for g in aut))
    print("W class",ii,"canonical deficit allocations with minimum two",len(Ds),flush=True)

    survivors=Counter()
    cert_examples={}
    for Dt in sorted(Ds):
        D=np.array(Dt)
        L=deg-4+D
        dw=int(sum(D))
        et=w+6+dw
        # Orient the two apexes by their footprints on the exposing edge.
        # For a (1,1) edge name the column missed by its first endpoint z.
        # For a (0,2) edge choose U<=B numerically; equality is allowed.
        root=min((a,b) for a,b in E if L[a]+L[b]==2)
        a,b=root
        if L[a]>L[b]:a,b=b,a
        assert L[a] in (0,1)
        opts=F[allowed & np.all(inc<=L,axis=1)]
        if L[a]==1:
            Us=opts[(inc[opts,a]==1)&(inc[opts,b]==0)]
            Bs=opts[(inc[opts,a]==0)&(inc[opts,b]==1)]
        else:
            Us=Bs=opts[(inc[opts,a]==0)&(inc[opts,b]==1)]
        if not len(Bs):continue
        # Density on W+z+z' depends only on the two footprint sizes.
        # For a red W-edge xy adjacent to z, the vertices of N_V(z)
        # missed by neither row must be independent (K5), hence <=5.
        for u0 in Us:
            u=int(u0)
            ok0=np.all(inc[Bs]+inc[u]<=L,axis=1)
            if L[a]==0:ok0 &= Bs>=u
            J=Bs[ok0]
            if not len(J):continue
            rem=L-inc[u]-inc[J]
            erem=rem[:,aidx]+rem[:,bidx]
            hits_u=inc[u,aidx]+inc[u,bidx]
            hits_b=inc[J[:,None],aidx]+inc[J[:,None],bidx]
            # Any W edge on which the combined misses across BOTH parts
            # cannot cover at least two distinct columns is impossible.
            union=(hits_u>0).astype(np.int8)+(hits_b>0).astype(np.int8)
            keep=np.all(erem+union>=2,axis=1)
            if not keep.any():continue
            J=J[keep]; rem=rem[keep]; erem=erem[keep];hits_b=hits_b[keep]
            hu=int(size[u]); hb=size[J]
            cap_u=np.min(np.where(hits_u==0,erem,99),axis=1)
            cap_b=np.min(np.where(hits_b==0,erem,99),axis=1)
            cap_both=np.min(np.where((hits_u==0)&(hits_b==0),erem,99),axis=1)
            for zz in (0,1):  # z-z' red iff 1
                for dz in range(6-dw):
                    for dy in range(6-dw-dz):
                        # deg_V(z) = (17-dz) - (12-hu) - zz
                        nz=5+hu-dz-zz
                        ny=5+hb-dy-zz
                        ev=et-nz-ny-zz
                        ok=(w+24-hu-hb+zz>=45)&(ev>=21)&(ev<=26)
                        ok &= (ev+nz>=28)&(ev+ny>=28)
                        ok &= (nz<=5+cap_u)&(ny<=5+cap_b)
                        if zz:
                            # For xy red in both apex neighbourhoods,
                            # none of the >= nz+ny-11 common V-neighbours
                            # may see both x and y in red.
                            ok &= (nz+ny-11<=cap_both)
                        # Every V+w is a 12-set. For V+w+w', enforce
                        # the analogous bound using whether ww' is red.
                        ok &= np.max(rem,axis=1)<=ev-17
                        for x,y in P:
                            ok &= rem[:,x]+rem[:,y]<=ev+22+int(G.has_edge(x,y))-36
                        for k in np.flatnonzero(ok):
                            v=int(J[k])
                            key=(dw,zz,dz,dy,int(ev[k]))
                            survivors[key]+=1
                            if key not in cert_examples:
                                cert_examples[key]=(Dt,(a,b),u,v)
    print("projected W+11 leaves",ii,sum(survivors.values()),
          "by (W deficit, apex edge, apex deficits, 11-side edges)",
          sorted(survivors.items()),"first surviving data",
          next(iter(cert_examples.items()),None),flush=True)
```
