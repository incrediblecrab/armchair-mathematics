```python
from itertools import product
from fractions import Fraction as F
import numpy as np

# r=sqrt(19)/2.  M/2 has polar decomposition R0(Ph+r Pu+r Pv).
# Search R=Q R0, s=r*m/D, t=r*n/D, so both basis matrices are rational.
h,u,v = np.array([[1,1,1],[1,-1,0],[1,1,-2]], dtype=np.int64)
H,U,V = 2*np.outer(h,h), 3*np.outer(u,u), np.outer(v,v)
M = np.array([[3,1,-2],[-2,3,1],[1,-2,3]], dtype=np.int64)
C = np.column_stack([np.cross(M[:,(i+1)%3],M[:,(i+2)%3]) for i in range(3)])
assert np.array_equal(M.T@C,38*np.eye(3,dtype=int))
assert np.array_equal(6*M.T@M,4*H+19*(U+V))

def labels(b):
    return np.array([z for z in product(range(-3,4),repeat=3)
                     if (0,0,0)<z and sum(i*i for i in z)<=b],dtype=np.int64).T
Z,W = labels(9),labels(6)

d,D = 16,48
qs = [(d,x,y,z) for x,y,z in product(range(-7,8),repeat=3)
      if abs(x)+abs(y)+abs(z)<=d]
def rot(q):
    a,x,y,z=q
    return [[a*a+x*x-y*y-z*z,2*(x*y-a*z),2*(x*z+a*y)],
            [2*(x*y+a*z),a*a-x*x+y*y-z*z,2*(y*z-a*x)],
            [2*(x*z-a*y),2*(y*z+a*x),a*a-x*x-y*y+z*z]]
Q=np.array([rot(q) for q in qs],dtype=np.int64)
N=np.array([sum(x*x for x in q) for q in qs],dtype=np.int64)
aligned=np.all(np.abs(Q@h)==N[:,None],axis=1)
assert np.all(Q.transpose(0,2,1)@Q==N[:,None,None]**2*np.eye(3,dtype=int))

grid=[m for m in range(1,2*D) if 4*D*D<=19*m*m<24*D*D]
branches={'axial':[(m,m) for m in grid],
          'strict split':[(m,n) for m in grid for n in grid if n<m],
          'strict flip':[(m,D) for m in range(D//2,D)]}
print('labels up to sign:',Z.shape[1],W.shape[1],'rotations:',len(qs),
      'grid:',grid[0],grid[-1],'denominator:',D,flush=True)
for name,shapes in branches.items():
    best={}
    eq=over=0
    eq_shapes=[]
    for m,n in shapes:
        A=M@(D*H+m*U+n*V)
        E=C@(m*n*H+D*n*U+D*m*V)
        az=np.abs(Q@(A@Z)).sum(axis=1).min(axis=1)
        ew=np.abs(Q@(E@W)).sum(axis=1).min(axis=1)
        den=(12*D)*(114*m*n)*N**2
        num=az*ew
        eq+=int((num==3*den).sum())
        over+=int((num>3*den).sum())
        if np.any(num==3*den): eq_shapes.append((m,n))
        for key,mask in [('all',np.ones(len(N),bool)),('off-diagonal',~aligned)]:
            ids=np.flatnonzero(mask)
            # Float only proposes the index; confirm maximality with integer cross-products.
            i=int(ids[np.argmax(num[ids]/den[ids])])
            a,b=int(num[i]),int(den[i])
            assert all(int(num[j])*b<=a*int(den[j]) for j in ids)
            f=F(a,b)
            if key not in best or f>best[key][0]:
                best[key]=(f,m,n,qs[i],F(int(az[i]),12*D*int(N[i])),
                           F(int(ew[i]),114*m*n*int(N[i])))
    print(name,'tested',len(shapes)*len(qs),'equal',eq,'above',over,
          'shapes with equality',len(eq_shapes),'best (product,m,n,q,lambda,dual)',best,flush=True)

for name,T,L,den in [('primal',M,Z,2),('dual',C,W,19)]:
    lengths=np.abs(T@L).sum(axis=0)
    print('axial equality control',name,'min',F(int(lengths.min()),den),
          'minimizing labels up to sign',L[:,lengths==lengths.min()].T.tolist())
```
