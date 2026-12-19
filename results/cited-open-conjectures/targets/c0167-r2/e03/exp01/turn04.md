```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, ceil, floor
import networkx as nx
import numpy as np

# Improve the necessary hereditary cutoff from 7 to 5.
# Label the seven nonempty mask classes 1,...,7. For disjoint nonzero masks
# i,j, every vertex of class i+j is complete to class i or to class j:
# otherwise e_u+e_v-e_w is in ker B and has C-quadratic form 2*A[u,v]>=0.
# Add the three S vertices to their singleton-bit classes. First distribute
# class 3 into 1 and 2. Then distribute class 7 into 4, 6, or enlarged 1:
# a vertex not complete to 4 or 6 is complete to both original 3 and 1
# (use 7=3+4=1+6). These placements leave just five cliques: 1,2,4,5,6.
#
# Thus sum_neg lambda^2 >= n-5 by convexity on within-clique contrasts.
# With L=lambda1,t=lambda2,s=max(lambda3,0), E=sum_{i>=3}(lambda_i+1)^2,
# failure of the strong trace bound implies E+s^2 < 5-2(L-t) <= 5.
# E+s^2 is nondecreasing under induced extension: interlace positive and
# negative eigenvalues of A+I separately, omitting its top two positives.
# Keep disconnected and triple-free parents to ensure exhaustive generation.

def rows(g):
    return tuple(sum(1<<v for v in g[u]) for u in range(len(g)))

def canonical(a):
    def visit(P):
        while True:
            masks=[sum(1<<i for i in c) for c in P]
            T=[]
            for c in P:
                b={}
                for u in c:
                    key=tuple((a[u]&m).bit_count() for m in masks)
                    b.setdefault(key,[]).append(u)
                T.extend(tuple(b[k]) for k in sorted(b))
            if len(T)==len(P):
                break
            P=T
        choices=[(len(c),i) for i,c in enumerate(P) if len(c)>1]
        if not choices:
            o=[c[0] for c in P]
            return tuple(sum(((a[u]>>v)&1)<<i for i,v in enumerate(o)) for u in o)
        _,i=min(choices)
        c=P[i]
        return min(visit(P[:i]+[(u,),tuple(v for v in c if v!=u)]+P[i+1:]) for u in c)
    return visit([tuple(range(len(a)))])

def pencil(a):
    n=len(a)
    A=np.array([[(r>>j)&1 for j in range(n)] for r in a],
               dtype=np.int64 if n<=14 else object)
    M=np.eye(n,dtype=A.dtype)
    cs=[1]
    adj=[]
    for k in range(1,n+1):
        adj.append(M)
        M=A@M
        tr=int(M.trace())
        assert tr%k==0
        cs.append(-tr//k)
        M.flat[::n+1]+=cs[-1]
    return np.array(cs,dtype=A.dtype),np.array(adj)

def nnonneg(cs):
    nz=[(i,c>0) for i,c in enumerate(cs) if c]
    return len(cs)-1-nz[-1][0]+sum(a[1]!=b[1] for a,b in zip(nz,nz[1:]))

@lru_cache(maxsize=256)
def shift_table(n,d):
    return [[(j,comb(n-j,k)*d**j,n-j-k) for j in range(n-k+1)]
            for k in range(n,-1,-1)]

def above(cs,p,d):
    n=len(cs)-1
    powers=[1]
    for _ in range(n):
        powers.append(powers[-1]*p)
    signs=[]
    for line in shift_table(n,d):
        v=sum(cs[j]*b*powers[k] for j,b,k in line)
        if v:
            signs.append(v>0)
    return sum(a!=b for a,b in zip(signs,signs[1:]))

@lru_cache(maxsize=200000)
def keep(cs):
    if nnonneg(cs)>3:
        return False
    n=len(cs)-1
    ev=sorted(np.roots(cs).real,reverse=True)
    d=128
    a,b=(ceil(v*d)+1 for v in ev[:2])
    h=max(0,floor(ev[2]*d)-1)
    if (n-2*cs[2]-5)*d*d < (d+a)**2+(d+b)**2-h*h:
        return True
    # Numerical roots propose endpoints only. All rejection is exact.
    return (a<0 or b<0 or above(cs,a,d)>0 or above(cs,b,d)>1
            or (h>0 and above(cs,h,d)<3))

def target(a):
    seen=1
    while True:
        t=seen
        for i,r in enumerate(a):
            if (seen>>i)&1:
                t|=r
        if t==seen:
            break
        seen=t
    if seen!=(1<<len(a))-1:
        return False
    return any(not ((a[i]>>j)&1 or (a[i]>>k)&1 or (a[j]>>k)&1)
               for i,j,k in combinations(range(len(a)),3))

@lru_cache(None)
def uniform_delta_256(cs):
    # Units of 1/256. Under arbitrary positive clique multiplicities the
    # positive shifted quotient eigenvalues increase, negative ones decrease.
    # Zero shifted roots stay zero, as do the extra shifted twin modes.
    q=above(cs,-1,1)-nnonneg(cs)
    b=-64*(1+q)
    ev=sorted(np.roots(cs).real,reverse=True)
    for j in range(2,len(ev)):
        u=ceil(16*ev[j])+1
        if u < -16 and above(cs,u,16)<=j:
            b+=u*(u+16)
    return b

def expand(pool):
    n=len(next(iter(pool)))
    V=(np.arange(1<<n)[:,None]>>np.arange(n))&1
    new=set()
    for a in pool:
        cs,adj=pencil(a)
        polys=np.tile(np.r_[cs,0],(1<<n,1))
        polys[:,2:]-=((V@adj)*V[None,:,:]).sum(axis=2).T
        oldclosed={r|(1<<i) for i,r in enumerate(a)}
        for p,row in enumerate(polys):
            if p not in oldclosed and keep(tuple(map(int,row))):
                child=tuple(r|(((p>>i)&1)<<n) for i,r in enumerate(a))+(p,)
                new.add(canonical(child))
    return new

# Closed-row-distinct parents suffice: join rows at Hamming distance one.
# Every coordinate labeling such an edge labels some edge of any spanning
# forest (follow the forest path), so <=n-1 coordinates are unsafe to delete.
pool=set()
for G in nx.graph_atlas_g():
    if len(G)==7:
        a=rows(G)
        if len({r|(1<<i) for i,r in enumerate(a)})==7 and keep(tuple(map(int,pencil(a)[0]))):
            pool.add(a)
for n in range(7,16):
    certs=[]
    for a in pool:
        if target(a):
            cs=tuple(map(int,pencil(a)[0]))
            assert nnonneg(cs)==3
            certs.append((uniform_delta_256(cs),a))
    print("order",n,"parents",len(pool),"target cores",len(certs),
          "weakest (256*Delta lower bound, row masks)",min(certs,default=None),
          "unresolved",sum(b<0 for b,_ in certs),flush=True)
    if not pool or n==15:
        break
    pool=expand(pool)
```
