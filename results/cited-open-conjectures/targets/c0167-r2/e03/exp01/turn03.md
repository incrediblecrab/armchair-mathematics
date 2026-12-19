```python
from collections import Counter
from functools import lru_cache
from math import comb
import networkx as nx
import numpy as np

# Try to bound the order of ALL possible true-twin-reduced counterexamples.
# The seven nonempty masks into S are cliques; put each s into its singleton-
# mask clique. Hence there is a partition into c<=7 cliques. Its n-c
# orthonormal within-clique contrasts have Rayleigh quotient -1, so Jensen
# for f(x)=min(x,0)^2 gives sum_{lambda<0} lambda^2 >= n-c.
#
# Put E=sum_{i>=3}(lambda_i+1)^2, s=max(lambda_3,0).
# If 2m < L^2+(t+1)^2 in the target class, then
#   E < n-1-2L,      2t+1 > n-c+s^2,
# whence E+s^2 < c-2(L-t) <= 7. Both E and s are nondecreasing
# under induced extension (interlace positive and negative shifted roots
# separately; lambda_2+1>=0), hence also under adding clique twins.
#
# A closed-row-distinct graph always has a vertex deletable while keeping
# rows distinct: form the graph on rows at Hamming distance one. Every
# coordinate labeling an edge labels some edge of any spanning forest
# (follow the forest path). Thus at most n-1 coordinates are unsafe.
# This lets us grow ONLY reduced parents, but must allow disconnected
# parents and parents with no independent triple.

def rows(g):
    return tuple(sum(1 << v for v in g[u]) for u in range(len(g)))

def canonical(a):
    n = len(a)
    def refine(P):
        while True:
            masks = [sum(1 << i for i in cell) for cell in P]
            T = []
            for cell in P:
                buckets = {}
                for i in cell:
                    key = tuple((a[i] & m).bit_count() for m in masks)
                    buckets.setdefault(key, []).append(i)
                T.extend(tuple(buckets[k]) for k in sorted(buckets))
            if len(T) == len(P):
                return T
            P = T
    def visit(P):
        P = refine(P)
        choices = [(len(c), j) for j, c in enumerate(P) if len(c)>1]
        if not choices:
            order = [c[0] for c in P]
            return tuple(sum(((a[u] >> v) & 1) << j for j,v in enumerate(order))
                         for u in order)
        _, j = min(choices)
        c = P[j]
        return min(visit(P[:j]+[(u,), tuple(v for v in c if v!=u)]+P[j+1:])
                   for u in c)
    return visit([tuple(range(n))])

def adjacency(a):
    return np.array([[(r >> j) & 1 for j in range(len(a))] for r in a],
                    dtype=np.int64)

def pencil(a):
    A = adjacency(a)
    n = len(a)
    M = np.eye(n, dtype=np.int64)
    cs = [1]
    adj = []
    for k in range(1, n+1):
        adj.append(M)
        M = A @ M
        tr = int(M.trace())
        assert tr % k == 0
        cs.append(-tr//k)
        M.flat[::n+1] += cs[-1]
    return np.array(cs, dtype=np.int64), np.array(adj)

def nnonneg(cs):
    nz = [i for i,c in enumerate(cs) if c]
    return len(cs)-1-nz[-1]+sum((cs[i]>0)!=(cs[j]>0) for i,j in zip(nz,nz[1:]))

def above(cs, p, d):
    # Positive-root count for d^n charpoly((x+p)/d); real-rooted.
    n = len(cs)-1
    z = [c*d**j for j,c in enumerate(cs)]
    w = [sum(z[j]*comb(n-j,k)*p**(n-j-k) for j in range(n-k+1))
         for k in range(n,-1,-1)]
    signs = [v>0 for v in w if v]
    return sum(i!=j for i,j in zip(signs,signs[1:]))

@lru_cache(maxsize=150000)
def keep(cs):
    n = len(cs)-1
    if nnonneg(cs)>3:
        return False
    # Floats propose endpoints only. Discard exclusively by exact integers.
    roots = sorted(np.roots(cs).real, reverse=True)[:3]
    D = 512
    a,b = [int(np.ceil(v*D))+1 for v in roots[:2]]
    h = max(0,int(np.floor(roots[2]*D))-1)
    if (n-2*cs[2]-7)*D*D < (D+a)**2+(D+b)**2-h*h:
        return True
    if a<0 or b<0 or above(cs,a,D)>0 or above(cs,b,D)>1:
        return True
    if h and above(cs,h,D)<3:
        return True
    return False

def indep3(a):
    n = len(a)
    for i in range(n):
        b = ((1<<n)-1) & ~a[i] & ~((1<<(i+1))-1)
        while b:
            j = (b & -b).bit_length()-1
            b &= b-1
            if b & ~a[j]:
                return True
    return False

def connected(a):
    seen=1
    while True:
        t=seen
        for i,r in enumerate(a):
            if (seen>>i)&1:
                t |= r
        if t==seen:
            return t==(1<<len(a))-1
        seen=t

def expand(pool):
    n = len(next(iter(pool)))
    masks = np.arange(1<<n, dtype=np.int64)
    V = (masks[:,None]>>np.arange(n)) & 1
    new = set()
    for a in pool:
        cs, adj = pencil(a)
        # Bordering by v: p_new(x)=x*p(x)-v^T adj(xI-A)v.
        polys = np.tile(np.r_[cs,0],(1<<n,1))
        polys[:,2:] -= ((V @ adj)*V[None,:,:]).sum(axis=2).T
        oldclosed = {r | (1<<i) for i,r in enumerate(a)}
        for p,row in enumerate(polys):
            if p in oldclosed:
                continue
            poly=tuple(map(int,row))
            if keep(poly):
                child=tuple(r|(((p>>i)&1)<<n) for i,r in enumerate(a))+(p,)
                new.add(canonical(child))
    return new

pool=set()
for G in nx.graph_atlas_g():
    if len(G)!=7:
        continue
    a=rows(G)
    if len({r|(1<<i) for i,r in enumerate(a)})==7 and keep(tuple(map(int,pencil(a)[0]))):
        pool.add(a)
for n in range(7,11):
    target=[a for a in pool if indep3(a) and connected(a)]
    print("order",n,"all unpruned reduced parents",len(pool),
          "connected independent-triple cores among them",len(target),
          "example",min(target,default=None),flush=True)
    if not pool or n==10:
        break
    pool=expand(pool)
```
