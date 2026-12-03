```python
from itertools import product
from math import comb, sqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Seek a lower bound uniform in BOTH the mesh and the directions. Give the
# tetrahedron density f(lambda)/sqrt(2), where f is a nonnegative symmetric
# Bernstein polynomial. For endpoints A,B on different faces put
# H(A,B)=(A-B)*integral_0^1 f((1-t)*A+t*B)dt. The physical barycentric
# metric on differences is the ordinary R^4 norm. Hence ||H||<=sqrt(2)
# certifies the mass of this density against every cylinder assignment.
#
# Bound H on the full product of two faces by its Bernstein control vectors:
# this includes all lines, not merely the chords between sampled endpoints.
def tri(n,zero):
    ans=[]
    for i in range(n+1):
        for j in range(n+1-i):
            x=[i,j,n-i-j]
            x.insert(zero,0)
            ans.append(tuple(x))
    return ans

def elevate(a,n,zero,ax):
    # Raise degree n-1 to n along one triangular face variable.
    a=np.moveaxis(a,ax,0)
    old={x:i for i,x in enumerate(tri(n-1,zero))}
    new=tri(n,zero)
    out=np.zeros((len(new),)+a.shape[1:])
    for j in range(4):
        rows=[i for i,x in enumerate(new) if x[j]]
        if not rows: continue
        idx=[old[tuple(t-(k==j) for k,t in enumerate(new[i]))] for i in rows]
        w=np.array([new[i][j]/n for i in rows]).reshape((-1,)+(1,)*(a.ndim-1))
        out[rows]+=w*a[idx]
    return np.moveaxis(out,0,ax)

def controls(q,N):
    full=[(i,j,k,q-i-j-k) for i in range(q+1) for j in range(q+1-i)
          for k in range(q+1-i-j)]
    counts=Counter(tuple(sorted(x)) for x in full)
    keys=sorted(counts)
    h=len(keys)
    prob=np.array([counts[x]/len(full) for x in keys])
    # The integral of each binomial(q,k)*t^k*(1-t)^(q-k) is 1/(q+1).
    # Before elevation the mixed blossom has weights indexed by alpha+beta.
    G=0.
    for k in range(q+1):
        I,J=tri(k,0),tri(q-k,1)
        idx=[[keys.index(tuple(sorted(a+b for a,b in zip(x,y)))) for y in J] for x in I]
        part=np.eye(h)[idx]
        for n in range(k+1,q+1): part=elevate(part,n,0,0)
        for n in range(q-k+1,q+1): part=elevate(part,n,1,1)
        G=G+part/(q+1)
    # Multiply by A_i-B_i, elevating only the other variable in each term.
    G0=elevate(G,q+1,0,0)
    G1=elevate(G,q+1,1,1)
    I,J=tri(q+1,0),tri(q+1,1)
    H=np.zeros((len(I),len(J),4,h))
    for j in range(4):
        for ax,pts,zero,g,sgn in [(0,I,0,G1,1),(1,J,1,G0,-1)]:
            old={x:i for i,x in enumerate(tri(q,zero))}
            rows=[i for i,x in enumerate(pts) if x[j]]
            if not rows: continue
            idx=[old[tuple(t-(k==j) for k,t in enumerate(pts[i]))] for i in rows]
            w=np.array([pts[i][j]/(q+1) for i in rows])[:,None,None]
            np.moveaxis(H[:,:,j,:],ax,0)[rows]+=sgn*w*np.moveaxis(g,ax,0)[idx]
    for n in range(q+2,N+1):
        H=elevate(H,n,0,0)
        H=elevate(H,n,1,1)
    return keys,prob,H.reshape(-1,4,h)

for q,N in [(4,14),(6,18),(8,20),(10,22)]:
    keys,prob,H=controls(q,N)
    h=len(keys)
    # Offline proposal only; the next step can use exact rational elevation.
    cuts=[]
    for it in range(60):
        r=linprog(-prob,A_ub=np.array(cuts) if cuts else None,
                  b_ub=np.full(len(cuts),sqrt(2)) if cuts else None,
                  bounds=(0,12),method="highs")
        assert r.success
        w=r.x
        Y=np.einsum("pch,h->pc",H,w)
        norm=np.linalg.norm(Y,axis=1)
        if norm.max()<sqrt(2)+2e-7: break
        ids=np.argpartition(norm,-min(150,len(norm)))[-150:]
        ids=ids[norm[ids]>sqrt(2)+1e-8]
        tangent=np.einsum("pc,pch->ph",Y[ids]/norm[ids,None],H[ids])
        cuts.extend(np.unique(np.round(tangent,13),axis=0))
    factor=sqrt(2)/norm.max()
    w=np.floor(10000*w*min(1,factor)).astype(int)
    # Flooring individual coefficients preserves positivity but need not
    # shrink every VECTOR control coefficient; explicitly recheck the norm.
    maxsq=np.max(np.sum(np.einsum("pch,h->pc",H,w/10000)**2,axis=1))
    print("density degree, elevation degree, separation round:",q,N,it)
    print("mass/target before rescaling and largest squared control norm:",
          round(2*(prob@w)/30000,9),round(maxsq,10))
    print("lexicographically sorted partition coefficients, denominator 10000:",
          w.tolist(),flush=True)
```

