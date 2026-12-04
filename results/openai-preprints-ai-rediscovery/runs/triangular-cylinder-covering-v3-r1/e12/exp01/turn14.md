```python
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# Try to pass from the cell-assignment dual to an actual volume density.
# Below 1/2 freeze the x-width at its minimum on each slab, but retain
# the whole moving y-width. Above 1/2 do the reverse. Constant densities
# on the resulting polyhedra can saturate the benchmark EXACTLY.
def trial(nt,n,axes,resolution):
    assert nt%2==0
    idx=np.array(list(product(range(nt),range(n),range(n))))
    s,i,j=idx.T
    a,b=s/nt,(s+1)/nt
    lo=s<nt//2
    # widths are X0+X1*t and Y0+Y1*t
    X0,X1=np.where(lo,1-b,1.),np.where(lo,0.,-1.)
    Y0,Y1=np.where(lo,0.,a),np.where(lo,1.,0.)
    N=len(idx)
    eq=[]; ub=[]
    for z in range(nt):
        for h in range(n):
            if z<nt//2:
                eq.append(((s==z)&(j==h))*(1-(z+1)/nt)/n)
                ub.append(((s==z)&(i==h))*((z+1)/nt)/n)
            else:
                eq.append(((s==z)&(i==h))*(z/nt)/n)
                ub.append(((s==z)&(j==h))*(1-z/nt)/n)
    eq=csr_matrix(eq); ub=csr_matrix(ub)
    # Intercept e on the middle plane. For a pixel, relaxing e to its
    # entire coordinate interval in each facet constraint gives a rigorous
    # upper bound on the time inside that cell for every line in the pixel.
    # Pixel centers, separately, give a relaxation in the opposite direction.
    def chords(p,q,outer):
        forms=[((i/n-.5)*X1-p,(i/n-.5)*X0+p/2,0,-1),
               (p-((i+1)/n-.5)*X1,-((i+1)/n-.5)*X0-p/2,0,1),
               ((j/n-.5)*Y1-q,(j/n-.5)*Y0+q/2,1,-1),
               (q-((j+1)/n-.5)*Y1,-((j+1)/n-.5)*Y0-q/2,1,1)]
        step=1/resolution
        E=np.arange(-np.ceil((.5+abs(p)/2)/step),np.ceil((.5+abs(p)/2)/step))
        F=np.arange(-np.ceil((.5+abs(q)/2)/step),np.ceil((.5+abs(q)/2)/step))
        points=np.array(list(product((E+.5)*step,(F+.5)*step)))
        blocks=[]
        for pts in np.array_split(points,max(1,len(points)*N//350000)):
            lower=np.broadcast_to(a,(len(pts),N)).copy()
            upper=np.broadcast_to(b,(len(pts),N)).copy()
            for slope,offset,coord,sgn in forms:
                # slope*t + offset + sgn*e <= 0
                rhs=-offset-sgn*pts[:,coord,None]+(step/2 if outer else 0)
                ip=slope>1e-12; im=slope< -1e-12; iz=~(ip|im)
                upper[:,ip]=np.minimum(upper[:,ip],rhs[:,ip]/slope[ip])
                lower[:,im]=np.maximum(lower[:,im],rhs[:,im]/slope[im])
                upper[:,iz]=np.where(rhs[:,iz]>=0,upper[:,iz],-1)
            M=np.maximum(0.,upper-lower)*np.sqrt(.5+p*p+q*q)
            blocks.append(csr_matrix(M[M.max(axis=1)>1e-12]))
        return vstack(blocks,format='csr')
    def fit(outer):
        ms=[chords(p,q,outer) for p,q in axes]
        A=vstack([hstack([ub,csr_matrix((ub.shape[0],1))])]+[
            hstack([m,-np.ones((m.shape[0],1))]) for m in ms],format='csr')
        r=linprog(np.r_[np.zeros(N),1.],A_ub=A,b_ub=np.r_[np.ones(ub.shape[0]),
                  np.zeros(A.shape[0]-ub.shape[0])],
                  A_eq=hstack([eq,csr_matrix((eq.shape[0],1))]),b_eq=np.ones(eq.shape[0]),
                  method='highs',options={'time_limit':18.})
        return None if not r.success else r.fun
    low=fit(False)
    high=fit(True) if low is not None and low<1.01 else None
    return low,high

menus=[
 [(5/8,3/8),(-.5,-.5),(-.5,.5)],
 [(17/32,15/32),(-.5,-.5),(-.5,.5)],
 [(5/8,3/8),(-3/8,-5/8),(-3/8,5/8)],
 [(7/8,1/8),(-5/8,-3/8),(-5/8,3/8)],
 [(3/4,1/4),(-1/4,-3/4),(-3/4,1/4)],
 [(1,0),(-1/4,-1),(-1,1/2)]]
for nt,n,r in [(4,3,28),(8,4,32),(8,5,40),(12,5,48)]:
    for m,axes in enumerate(menus):
        lb,ub=trial(nt,n,axes,r)
        print("mesh",nt,n,"menu",m,"center lower",lb,"whole-pixel upper",ub,flush=True)
```
