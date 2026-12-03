```python
from itertools import product, combinations, islice
from math import comb
import numpy as np

def exchangeable_search(k):
    # All quadratics invariant under permuting the k pairs and swapping each pair:
    # q = a S^2 + b S + c T + h, S = sum(r_j-1), T = sum((r_j-1)^2).
    # Make the signs strict by a constant shift. A tiny S^2 perturbation,
    # complementation and positive rescaling then allow a=1 for cut maximization.
    states = [(u,v) for u in range(k+1) for v in range(k+1-u)]  # counts of 0 and 2
    ix = {r:i for i,r in enumerate(states)}
    F = np.array([(v-u,v+u,1) for u,v in states], dtype=np.int64)
    H = F[:,0]**2
    edges = []
    for i,(u,v) in enumerate(states):
        s = k-u-v
        mass = comb(k,u)*comb(k-u,v)*2**s
        if u: edges.append((i,ix[u-1,v],2*u*mass))
        if s: edges.append((i,ix[u,v+1],s*mass))
    L,R,W = np.array(edges,dtype=np.int64).T
    assert int(W.sum()) == k*4**k
    symmetric = 2*k*comb(2*k,k)
    best = symmetric
    witness = (2,0,0,-1)
    triples = combinations(range(len(states)),3)
    eps_signs = list(product((-1,1),repeat=3))
    # For any realizable strict labels y, each sufficiently small eps>0 makes
    # y_i*(H_i + F_i @ theta) >= eps feasible. This pointed polyhedron has
    # a vertex: three independent constraints are tight. Some signed basis
    # recurs for arbitrarily small eps. Enumerate those bases symbolically.
    while batch := list(islice(triples,128)):
        B = np.array(batch)
        M = F[B]
        adj = np.stack([np.cross(M[:,1],M[:,2]),np.cross(M[:,2],M[:,0]),
                        np.cross(M[:,0],M[:,1])],axis=1)
        det = (M[:,0]*adj[:,0]).sum(axis=1)
        keep = det!=0
        if not keep.any(): continue
        B,adj,det = B[keep],adj[keep],det[keep]
        base = -(adj*H[B][:,:,None]).sum(axis=1)
        Q = det[:,None]*H + base@F.T
        for e in eps_signs:
            slope = (adj*np.array(e)[None,:,None]).sum(axis=1)
            D = slope@F.T
            ok = ~((Q==0)&(D==0)).any(axis=1)
            Y = (Q>0)|((Q==0)&(D>0))
            scores = ((Y[:,L]!=Y[:,R])@W)*ok
            j = scores.argmax()
            if scores[j]>best:
                scale = 1+int(abs(D[j]).max())
                witness = (int(scale*det[j]),*map(int,scale*base[j]+slope[j]))
                values = witness[0]*H+F@witness[1:]
                assert (values!=0).all() and int(((values[L]>0)!=(values[R]>0))@W)==scores[j]
                best = int(scores[j])
    print(dict(k=k,n=2*k,exchangeable_optimum=best,symmetric=symmetric,
               coefficients_S2_S_T_1=witness),flush=True)

for k in range(2,13):
    exchangeable_search(k)
```
