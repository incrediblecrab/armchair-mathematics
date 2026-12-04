```python
from itertools import product, combinations
from fractions import Fraction as F
import numpy as np

# Exact normalized polar-vertex test for the octant mesh, now for ALL axes.
# Signed coordinate permutations preserve the collection of O_s and permute masks,
# so take directions a>=b>=c>=0. Split at a=b+c to linearize every visible face.
S=np.array(list(product((-1,1),repeat=3)),dtype=np.int64)
windows=np.array(list(product((-1,0,1),repeat=3)),dtype=np.int64)
chambers=[np.array(R,dtype=np.int64) for R in
          (((1,0,0),(1,1,0),(2,1,1)),((1,1,0),(2,1,1),(1,1,1)))]

def vertices(G):
    # x>=0; Gx<=1. Every row of G is nonnegative in ray coordinates.
    A=np.vstack([G,-np.eye(3,dtype=np.int64)])
    b=np.r_[np.ones(len(G),dtype=np.int64),np.zeros(3,dtype=np.int64)]
    I=np.array(list(combinations(range(len(A)),3)))
    X,Y,Z=A[I[:,0]],A[I[:,1]],A[I[:,2]]
    YZ,ZX,XY=np.cross(Y,Z),np.cross(Z,X),np.cross(X,Y)
    D=(X*YZ).sum(axis=1)
    N=YZ*b[I[:,0],None]+ZX*b[I[:,1],None]+XY*b[I[:,2],None]
    N=N*np.sign(D)[:,None]; D=abs(D)
    good=(D>0)&np.all(N@A.T<=D[:,None]*b,axis=1)
    return N[good],D[good]

best=[F(0)]*9; witness=[None]*9
largest_rows=0; vertex_count=0
for R in chambers:
    ray_interior=R.sum(axis=0)
    # Benefit of one orthant in twice-area units. Exposed boundary triangles
    # of each truncated octahedron project with pairwise disjoint interiors.
    forms=[]
    for sig in windows:
        accepts=np.all((S==sig)|(sig==0),axis=1)
        for flip in (-1,1):
            outer=(flip*S)*((flip*S)@ray_interior>0)[:,None]
            cuts=np.maximum(-flip*sig,0)
            forms.append(((outer+cuts)*accepts[:,None])@R.T)
    forms=np.array(forms)
    for m in range(1,256):
        idx=[i for i in range(8) if m>>i&1]
        n=len(idx)
        G=np.unique(forms[:,idx,:].sum(axis=1),axis=0)
        # Discard pointwise dominated linear prices on x>=0.
        G=np.array([g for g in G if not np.any(
            np.all(G>=g,axis=1)&np.any(G>g,axis=1))])
        assert np.all(G>=0) and np.all(G.max(axis=0)>0)
        largest_rows=max(largest_rows,len(G))
        N,D=vertices(G)
        vertex_count+=len(D)
        sq=((N@R)**2).sum(axis=1)
        for s,d,v in zip(sq,D,N@R):
            q=F(int(s),int(d)**2)
            if q>best[n]:
                best[n]=q
                witness[n]=(m,tuple(F(int(i),int(d)) for i in v))
print('max nondominated rows',largest_rows,'feasible nonsingular triples',vertex_count)
for n in range(1,9):
    # Normalize max twice-area lower bound to 1. Convexity of ||v||²
    # reduces its maximum to these exact vertices.
    print(n,'max norm²',str(best[n]),'mask and maximizing direction',witness[n])
    assert best[n]==F(8,(2*((n+1)//2))**2)
```
