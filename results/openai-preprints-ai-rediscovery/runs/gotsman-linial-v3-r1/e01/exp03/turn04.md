```python
from itertools import product, combinations, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
import numpy as np

def matrix_search(k):
    # Centered pair weights s_j=r_j-1. Search q=s^T A s+b^T s
    # with every independent entry of A and b in {-1,0,1}.
    # Unlike the raw monomial box, this includes (sum_j s_j)^2.
    pairs = list(combinations(range(k), 2))
    E = len(pairs)
    powers = 3**np.arange(E, dtype=np.int64)
    ids = np.arange(3**E)
    cross = ((ids[:, None] // powers) % 3 - 1).astype(np.int16)
    def encode(c):
        return (c+1) @ powers
    flips, swaps = [], []
    for i in range(k):
        flips.append(encode(cross * np.array([-1 if i in p else 1 for p in pairs])))
        if i+1 < k:
            perm = list(range(k))
            perm[i:i+2] = [i+1, i]
            swaps.append(encode(cross[:, [pairs.index(tuple(sorted((perm[u], perm[v]))))
                                          for u,v in pairs]]))

    grid = list(product((-1,0,1), repeat=k))
    ix = {s:i for i,s in enumerate(grid)}
    F = np.array(grid,dtype=np.int16).T
    H = np.array([2*F[u]*F[v] for u,v in pairs],dtype=np.int16)
    edges = []
    for i,s in enumerate(grid):
        mass = 2**s.count(0)
        for j,t in enumerate(s):
            if t<1:
                edges.append((i,ix[s[:j]+(t+1,)+s[j+1:]],(1-t)*mass))
    L,R,W = np.array(edges).T
    assert W.sum()==k*4**k
    best, reps, maximizers = -1, 0, 0
    types = list(product((-1,0,1),(0,1)))
    for T in combinations_with_replacement(types,k):
        # Reflect s_j so b_j>=0, then sort the (A_jj,b_j) types.
        # Negating q and all s leaves the attainable cut counts unchanged.
        if T>tuple(sorted((-d,b) for d,b in T)): continue
        orb = ids.copy()
        for i,(d,b) in enumerate(T):
            if b==0: orb=np.minimum(orb,orb[flips[i]])
        gens=[swaps[i] for i in range(k-1) if T[i]==T[i+1]]
        while gens:
            old=orb
            for g in gens: orb=np.minimum(orb,orb[g])
            if np.array_equal(old,orb): break
        use=ids[ids==orb]
        reps+=len(use)
        diag,lin=np.array(T,dtype=np.int16).T
        base=diag@(F*F)+lin@F
        for off in range(0,len(use),128):
            J=use[off:off+128]
            V=cross[J]@H+base
            low=int(V.min())
            width=int(V.max())-low+1
            offsets=np.arange(len(J))[:,None]*width-low
            a,b=V[:,L],V[:,R]
            w=np.broadcast_to(W,a.shape).ravel()
            def hist(h):
                # Float64 bincount is exact here: each integer bin is at most k*4^k.
                return np.bincount((offsets+h).ravel(),weights=w,
                                   minlength=len(J)*width).astype(np.int64)
            cuts=(hist(np.minimum(a,b))-hist(np.maximum(a,b))).reshape(len(J),width).cumsum(axis=1)
            assert not cuts[:,-1].any()
            peak=cuts.max(axis=1)
            mx=int(peak.max())
            if mx>best:
                best,maximizers=mx,0
                j=int(peak.argmax())
                c=cross[J[j]]
                t=low+int(cuts[j].argmax())+1
                witness=(diag.tolist(),lin.tolist(),c.tolist(),t)
                Y=(base+c@H>=t)
                assert int((Y[L]!=Y[R])@W)==best
            if mx==best:
                maximizers+=int((peak==best).sum())
    print(dict(k=k,raw_polynomials=3**(2*k+E),representatives_tested=reps,
               maximizing_representatives=maximizers,undirected_cut=best,
               symmetric_cut=2*k*comb(2*k,k),influence=str(Fraction(2*best,4**k)),
               ratio_squared=str(Fraction(best**2,16**k*2*k)),
               witness_diag_linear_upperTriangle_threshold=witness),flush=True)

for k in (2,3,4,5):
    matrix_search(k)
```
