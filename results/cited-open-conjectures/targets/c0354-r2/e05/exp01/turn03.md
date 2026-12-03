```python
from itertools import product
from math import comb, prod
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, bmat
from scipy.sparse.csgraph import dijkstra

start = monotonic()
d = np.array([9,2,2,1,1,1,12,1,1], dtype=np.int16)
M = 170532508
V, W, masks, common = [], [], [], 0
for v in product(*(range(int(z)+1) for z in d)):
    a,b,c,e,f,g,h,s,t = v
    k = sum(v)
    inside = (a+s+b+c, a+s+c+e+f, a+s+b+e+g)
    m = sum(1<<j for j,z in enumerate(inside) if z >= 8 and k-z <= 7)
    if m:
        w = prod(comb(int(z),i) for z,i in zip(d,v))
        if m == 7:
            common += w
        else:
            V.append(v); W.append(w); masks.append(m)
idx = {v:i for i,v in enumerate(V)}
swap = np.array([idx[(a,c,b,e,g,f,h,s,t)] for a,b,c,e,f,g,h,s,t in V])
V = np.array(V, dtype=np.int16)
W, masks = np.array(W, dtype=np.int64), np.array(masks)
N, K = len(V), V.sum(axis=1)
assert all(common+W[(masks&m)!=0].sum()==M for m in (1,2,4))
adj = np.zeros((N,N), dtype=bool)
for i in range(N):
    j = np.flatnonzero((masks[i+1:] & masks[i]) == 0)+i+1
    ov = np.maximum(0,V[j]+V[i]-d).sum(axis=1)
    j = j[ov <= np.maximum(1,K[j]+K[i]-29)]
    adj[i,j] = adj[j,i] = True
keys, reps, grp = {}, [], []
for i,row in enumerate(np.packbits(adj,axis=1)):
    key = (int(masks[i]),row.tobytes())
    if key not in keys:
        keys[key] = len(reps); reps.append(i)
    grp.append(keys[key])
grp, reps = np.array(grp), np.array(reps)
A = adj[np.ix_(reps,reps)]
del adj, keys
G, m = len(reps), masks[reps]
sg = grp[swap[reps]]
assert np.array_equal(sg[grp],grp[swap])
_, orb = np.unique(np.minimum(np.arange(G),sg),return_inverse=True)
orb = orb.ravel()
D = int(orb.max())+1
w = np.zeros(D,dtype=np.int64)
np.add.at(w,orb[grp],W)

# Separate cycles on the actual twin quotient, not on the symmetry-folded
# graph. Only fold a row after verifying its edges on the actual quotient.
ii,jj = np.nonzero(np.triu(A,1))
edges = set(tuple(sorted((int(orb[i]),int(orb[j])))) for i,j in zip(ii,jj))
tri = set()
for i in np.flatnonzero(m==1):
    if i > sg[i]:
        continue
    q,r = np.flatnonzero(A[i] & (m==2)), np.flatnonzero(A[i] & (m==4))
    b,c = np.nonzero(A[np.ix_(q,r)])
    tri.update(tuple(sorted((int(orb[i]),int(u),int(v))))
               for u,v in zip(orb[q[b]],orb[r[c]]))
rows = sorted(edges)+sorted(tri)
seen = set(rows)
print("marked quotient vertices, symmetry variables, edge and triangle rows:",
      G,D,len(edges),len(tri),flush=True)

best = Fraction(171008896000001,1000000)
for it in range(35):
    lengths = np.fromiter(map(len,rows),dtype=int,count=len(rows))
    rhs = lengths//2
    rr = np.repeat(np.arange(len(rows)),lengths)
    cc = np.fromiter((i for row in rows for i in row),dtype=int,count=len(rr))
    B = coo_matrix((np.ones(len(rr)),(rr,cc)),shape=(len(rows),D)).tocsr()
    left = 278-(monotonic()-start)
    if left < 3:
        break
    res = linprog(-w,A_ub=B,b_ub=rhs,bounds=(0,1),method="highs",
                  options={"time_limit":min(80.,left)})
    if not res.success:
        print("LP stopped:",res.message,flush=True)
        break

    # Pay for all uncovered coefficients by the valid bound x_i <= 1.
    # This upper bound does not assume the solver's dual is exactly feasible.
    den = 10**8
    y = np.maximum(0,np.rint(-res.ineqlin.marginals*den)).astype(np.int64)
    cover = np.zeros(D,dtype=np.int64)
    np.add.at(cover,cc,y[rr])
    ub = common + Fraction(int(rhs@y)+int(np.maximum(0,den*w-cover).sum()),den)
    best = min(best,ub)
    assert ub >= M
    print("round",it,"exact UB",ub,"floor",ub.numerator//ub.denominator,
          "positive dual rows by length",dict(Counter(lengths[y>0].tolist())),
          "seconds",round(monotonic()-start,1),flush=True)
    if ub < M+1:
        print("EXCLUDED M+1 for all whole marked profiles, without imposing symmetry on the family.",
              flush=True)
        break

    x = res.x[orb]
    # The cost of an odd closed walk is its length minus twice the
    # sum of its vertex densities. Cost < 1 is exactly a violated cut.
    cost = np.maximum(0.,1-x[ii]-x[jj])+1e-9
    half = csr_matrix((np.r_[cost,cost],(np.r_[ii,jj],np.r_[jj,ii])),shape=(G,G))
    graph = bmat([[None,half],[half,None]],format="csr")
    new = {}
    for off in range(0,G,96):
        roots = np.arange(off,min(G,off+96))
        dist,pred = dijkstra(graph,directed=True,indices=roots,return_predecessors=True,
                             limit=1-1e-7)
        for k,r in enumerate(roots):
            if not np.isfinite(dist[k,r+G]):
                continue
            path = [r+G]
            while path[-1] != r:
                p = int(pred[k,path[-1]])
                assert p >= 0
                path.append(p)
            seq = [int(u%G) for u in path[::-1]]
            # Opposite-parity copies may project to a repeated vertex:
            # use the shortest odd closed subwalk between repetitions.
            pos = {}
            lo,hi = 0,len(seq)-1
            for b,u in enumerate(seq):
                if u in pos and (b-pos[u])%2 and b-pos[u] < hi-lo:
                    lo,hi = pos[u],b
                pos[u] = b
            cycle = seq[lo:hi]
            assert len(cycle)>=3 and len(cycle)%2 and len(set(cycle))==len(cycle)
            assert all(A[u,v] for u,v in zip(cycle,cycle[1:]+cycle[:1]))
            row = tuple(sorted(int(orb[u]) for u in cycle))
            if row not in seen and res.x[list(row)].sum() > len(row)//2+1e-8:
                new[row] = cycle
    if not new:
        print("No separated odd-cycle cut. One fractional support histogram:",
              Counter(Fraction(float(z)).limit_denominator(1000).__str__()
                      for z in res.x if 1e-7<z<1-1e-7).most_common(15),flush=True)
        break
    rows.extend(sorted(new)); seen.update(new)
    print("added actual conflict cycles by length:",dict(Counter(map(len,new))),flush=True)
print("marked integer optimum bracket",M,best.numerator//best.denominator,flush=True)
```
