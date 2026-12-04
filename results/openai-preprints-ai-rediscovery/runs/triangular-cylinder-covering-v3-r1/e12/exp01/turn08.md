```python
from itertools import product, combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

# Price whole transverse bins for arbitrary measurable choices of t, not
# just a particular t-mesh. Randomly truncate each convex fraction window:
# [0,T] viewed forward or [T,1] viewed backward. The cap at T earns
# projected area even when all lateral-wall certificates together fail.
def certificate(n, nt, axes, want_mix=False):
    intervals = list(combinations(range(n+1), 2))
    ws = list(product(intervals, intervals, (1,-1)))
    cuts = np.arange(nt+1)/nt
    assert nt % 2 == 0
    i,j = np.indices((n,n)).reshape(2,-1)
    l,r,d,u,flip = np.array([(l,r,d,u,f) for (l,r),(d,u),f in ws]).T[:,:,None]
    inside = (l<=i)&(i<r)&(d<=j)&(j<u)
    # A column is (window, cutoff law). Law 0 = full, law k+1 = uniform
    # cutoff in the kth mesh interval. The same mixture must work for all
    # requested directions, enabling a later slope-region certificate.
    rows=[]; rhs=[]
    for p,q in axes:
        length=(.5+p*p+q*q)**.5
        wx=(np.maximum(0,flip*(.5-l/n-p))*(i==l)+
            np.maximum(0,flip*(r/n-.5+p))*(i==r-1))*inside
        wy=(np.maximum(0,flip*(d/n-.5-q))*(j==d)+
            np.maximum(0,flip*(.5-u/n+q))*(j==u-1))*inside
        for k,(a,b) in enumerate(zip(cuts,cuts[1:])):
            values=[]
            for t in (a,(a+b)/2,b):
                wall=n*(t*wx+(1-t)*wy)
                probs=np.clip((t-cuts[:-1])*nt,0,1)
                survive=np.where(flip[:,None,:]>0,1-probs[None,:,None],probs[None,:,None])
                cap=np.zeros(nt); cap[k]=nt*t*(1-t)
                mat=wall[:,None,:]*survive+inside[:,None,:]*cap[None,:,None]
                mat=np.concatenate((wall[:,None,:],mat),axis=1)
                values.append(mat.reshape(-1,n*n).T)
            A,M,B=values
            # One-sided cap-density values at breakpoints. Nonnegative
            # degree-two Bernstein coefficients certify the entire interval.
            for X,t in ((A,a),(2*M-(A+B)/2,(a+b)/2),(B,b)):
                rows.append(csr_matrix(-X))
                rhs.extend([length*min(t,1-t)]*(n*n))
    from scipy.sparse import vstack
    A=hstack((vstack(rows),np.array(rhs)[:,None]),format='csr')
    L=A.shape[1]-1
    res=linprog(np.r_[np.zeros(L),-1.],A_ub=A,b_ub=np.zeros(A.shape[0]),
                A_eq=np.r_[np.ones(L),0.][None,:],b_eq=[1.],method="highs")
    assert res.success,res.message
    if want_mix:
        mix=[(ws[z//(nt+1)],z%(nt+1),round(float(res.x[z]),9))
             for z in np.flatnonzero(res.x[:-1]>1e-8)]
        print("common mixture",mix,flush=True)
    return -res.fun

pq=[(.5,.5),(.53125,.46875),(.625,.375),(.875,.125),
    (.375,.375),(.625,.625),(.75,.5),(.5,.25),(.5,0.),(.25,.25),
    (0.,0.),(1.,.25),(1.5,.75),(2.,1.),(4.,4.)]
for n,nt in [(2,2),(2,6),(3,4),(4,4),(6,2)]:
    sample=pq if n<=3 else pq[:8]
    print("bins",n,"cut intervals",nt,[(a,round(certificate(n,nt,[a]),7)) for a in sample],
          flush=True)

# Flux signs are fixed in the indicated rectangles for the 2x2 bin grid.
# A common mixture covering the vertices covers the rectangle by convexity
# of the physical norm and linearity of the flux on that slope chamber.
for lo,hi,bottom,top in [(.5,.625,.375,.5),(.5,1.,0.,.5),
                         (0.,.5,0.,.5),(.5,1.,.5,1.)]:
    corners=list(product((lo,hi),(bottom,top)))
    print("rectangle",corners,"certified factor",
          certificate(2,4,corners,want_mix=hi==.625),flush=True)
```
