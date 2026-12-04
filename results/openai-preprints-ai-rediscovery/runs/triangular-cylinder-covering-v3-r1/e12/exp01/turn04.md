```python
import itertools as I
import numpy as np

# Coarse adaptive cells: cut at the 1/2 breakpoint in all three matchings.
# Try to certify all slope triples simultaneously. In Cartesian sign-tetrahedron
# coordinates each cell contains O_s=conv(0,s1*e1,s2*e2,s3*e3).
# Aim to assign each cell mass 1/(4 sqrt(2)); total = A_min/2.
S=np.array(list(I.product((-1,1),repeat=3)))
subs=np.array([[(m>>i)&1 for i in range(8)] for m in range(1,256)])
n=subs.sum(axis=1)
# A single convex "window": intersect the central octahedron with coordinate
# halfspaces. The visible faces belonging to selected cells project disjointly.
# Double their projected areas are positive parts of integer linear forms.
windows=[]
for signs in I.product((-1,0,1),repeat=3):
    sig=np.array(signs)
    accept=np.all((S==sig)|(sig==0),axis=1)
    windows.append((accept,sig))

def bounds(U):
    best=np.zeros((len(U),255))
    for accept,sig in windows:
        for flip in (-1,1):
            V=flip*U
            twice=np.maximum(0,V@S.T)
            # Each selected octahedral orthant has one triangle on each cut face.
            twice=(twice+np.maximum(0,-V*sig).sum(axis=1)[:,None])*accept
            price=np.einsum('ui,mi->um',twice,subs)
            best=np.maximum(best,price)
    return best*2*np.sqrt(2)/n

pqs=[(p/64,q/64) for p in range(65) for q in range(p+1)]
U=np.array([(1.,p,q) for p,q in pqs])
U/=np.linalg.norm(U,axis=1)[:,None]
B=np.vstack([bounds(a) for a in np.array_split(U,12)])
for k in range(1,9):
    idx=np.where(n==k)[0]
    row,j=np.unravel_index(B[:,idx].argmin(),(len(U),len(idx)))
    m=idx[j]+1
    print(k,"worst lower/required",round(B[row,m-1],10),"mask",m,
          "slope chamber",pqs[row],"failing masks",sum(B[:,idx].min(axis=0)<1-1e-10))
```
