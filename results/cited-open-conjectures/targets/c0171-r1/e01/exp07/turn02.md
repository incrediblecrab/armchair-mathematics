```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import isqrt, lcm
import numpy as np
import sympy as sp

# Reduce every route of length >=5 by two, repeatedly. The inverse operation
# subdivides a line-graph edge twice and adds exactly 1 to R (two 2--2 terms).
# It adds at most 1 to radius: take a BFS tree from a center. If the edge is
# in the tree, its subdivided tree has diameter <=2r+2; otherwise attach one
# new vertex to each endpoint in the tree. This also works one copy at a time.
#
# The reduced lengths are 1..4. From an edge midpoint incident to joint 0,
# any joint is within 4.5, and each target is within 1.5 (bundles) or 3.5
# (arms) of a joint. Thus reduced radii are <=6 or <=8, respectively.
#
# Let K=sum(k_i). At a joint of degree h, at least h-2 incident edges have
# line degree <=h (only two could go directly to other joints). Their pairs
# contribute >=(h-2)(h-3)/(2h) >= (h-5)/2. Sum over the three joints.
# Bundles: R >= K-4.5, hence slack >3 for K>=14.
# Arms: additionally count the K two-edge-arm internal pairs, giving
# R >= (K-6)/2 + K/sqrt(K+3), hence slack >3 for K>=20.
# Enumerate the complete remaining domain, including zero multiplicities.

S = lcm(*range(1,31))
W = np.array([0] + [isqrt(S*S//p) for p in range(1,1601)], dtype=np.int64)
def mult(g,k):
    return 1 if g < 0 else k[g]

def geometry(kind, cap):
    opts = [[(a,b) for a in range(1,5)
             for b in (range(1,5) if kind=="arms" else
                       range(2,5) if cap[i] else [2])] for i in range(3)]
    P = np.array(list(product(*opts)), dtype=np.int64)
    Q = []
    for i in range(3):
        u,v = (i+1)%3,(i+2)%3
        a,b = P[:,i,0],P[:,i,1]
        Q.append((u,v,a,-1))
        if kind=="arms":
            Q.append((i,-1,b,-1))
            if cap[i]:
                Q.append((i,-1,np.full(len(P),2),i))
        elif cap[i]:
            Q.append((u,v,b,i))

    D = [[np.full(len(P),0 if i==j else 100) for j in range(3)] for i in range(3)]
    for u,v,L,g in Q:
        if v>=0:
            D[u][v] = D[v][u] = np.minimum(D[u][v],L)
    for t,i,j in product(range(3),repeat=3):
        D[i][j] = np.minimum(D[i][j],D[i][t]+D[t][j])
    rad = np.full(len(P),100)
    for s,(u,v,L,g) in enumerate(Q):
        for x in range(int(L.max())):
            A = [x+1+d for d in D[u]]
            if v>=0:
                A = [np.minimum(a,L-x+d) for a,d in zip(A,D[v])]
            ecc = np.zeros(len(P),dtype=np.int64)
            for t,(a,b,M,f) in enumerate(Q):
                for y in range(int(M.max())):
                    d = A[a]+y
                    if b>=0:
                        d = np.minimum(d,A[b]+M-1-y)
                    if s==t and mult(g,cap)==1:
                        d = np.minimum(d,abs(x-y))
                    ecc = np.maximum(ecc,np.where(y<M,d,0))
            rad = np.minimum(rad,np.where(x<L,ecc,100))
    assert rad.max() <= (6 if kind=="bundles" else 8)
    return P,Q,rad

def edge_terms(Q,k):
    h = [0]*3
    for u,v,L,g in Q:
        c = mult(g,k)
        h[u] += c
        if v>=0:
            h[v] += c
    bags = [[] for _ in h]
    terms = []
    for u,v,L,g in Q:
        c = mult(g,k)
        a,b = h[u],h[v] if v>=0 else 1
        x,y = np.where(L==1,a+b-2,a),np.where(L==1,a+b-2,b)
        bags[u].append((x,c))
        if v>=0:
            bags[v].append((y,c))
        terms.extend([(x*y,c*(L==2)),(2*x,c*(L>=3)),(2*y,c*(L>=3)),
                      (4,c*np.maximum(L-3,0))])
    for bag in bags:
        for i,(x,c) in enumerate(bag):
            if c>=2:
                terms.append((x*x,c*(c-1)//2))
            for y,f in bag[:i]:
                terms.append((x*y,c*f))
    return terms

for kind,limit in [('bundles',13),('arms',19)]:
    counts = [0]*4
    negative_lower = [0]*4
    bestlo = [10**18]*4
    pool = [{} for _ in counts]
    for cap in combinations_with_replacement(range(3),3):
        P,Q,rad = geometry(kind,cap)
        n = len(P)
        j = sum(c>0 for c in cap)
        for k in product(*[[c] if c<2 else range(2,limit+1) for c in cap]):
            if sum(k)>limit or tuple(sorted(k))!=k:
                continue
            terms = edge_terms(Q,k)
            lo = -rad*S
            for p,c in terms:
                lo = lo + W[p]*c
            counts[j] += n
            negative_lower[j] += int(np.count_nonzero(lo<0))
            # There are <1000 line edges (at most three 22-cliques plus
            # 3 internal adjacencies for each of <=25 physical routes).
            # All exact minima must occur within 1000 units of the best floor sum.
            b = int(lo.min())
            if b > bestlo[j]+1000:
                continue
            bestlo[j] = min(bestlo[j],b)
            pool[j] = {key:z for key,z in pool[j].items() if z[0]<=bestlo[j]+1000}
            near = np.flatnonzero(lo <= bestlo[j]+1000)
            pp = [np.broadcast_to(p,(n,))[near] for p,c in terms]
            cc = [np.broadcast_to(c,(n,))[near] for p,c in terms]
            for t,i in enumerate(near):
                hist = Counter()
                for ps,cs in zip(pp,cc):
                    hist[int(ps[t])] += int(cs[t])
                hist[1] -= int(rad[i])
                key = tuple(sorted((p,c) for p,c in hist.items() if c))
                if key not in pool[j]:
                    witness = tuple((int(a),int(b),c) for (a,b),c in zip(P[i],k))
                    pool[j][key] = int(lo[i]),witness,int(rad[i])
    for j in range(4):
        vals = {}
        for key,(_,w,r) in pool[j].items():
            val = sp.expand(sum(c/sp.sqrt(p) for p,c in key))
            vals.setdefault(val,(w,r,key))
        m = sp.Min(*vals)
        assert m in vals and (m>=0)==sp.true
        print(kind,"active",j,"assignments",counts[j],"negative lower bounds",negative_lower[j],
              "exact min",m,"witness,rad,signed product histogram",vals[m],flush=True)
```
