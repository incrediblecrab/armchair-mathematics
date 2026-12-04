```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, block_diag, eye, kron

# Adaptive transverse cuts. Do not prescribe equal demand in the cells:
# only the horizontal marginals are forced by the equality benchmark.
# Optimize one common piecewise quadratic demand profile and independent
# projected-window mixtures for the three oblique axes.
def solve(X,Y,axes,nt=4):
    X,Y=np.array(X),np.array(Y)
    nx,ny=len(X)-1,len(Y)-1
    n=nx*ny
    i,j=np.indices((nx,ny)).reshape(2,-1)
    dx=np.diff(X)[i]; dy=np.diff(Y)[j]
    W=list(product(combinations(range(nx+1),2),combinations(range(ny+1),2),(1,-1)))
    l,r,d,u,f=np.array([(l,r,d,u,f) for (l,r),(d,u),f in W]).T[:,:,None]
    inside=(l<=i)&(i<r)&(d<=j)&(j<u)
    cuts=np.linspace(0,1,nt+1)
    times=np.array([t for a,b in zip(cuts,cuts[1:]) for t in (a,(a+b)/2,b)])
    H=len(times)*n
    def flux(p,q):
        wx=dy*((i==l)*np.maximum(0,f*(.5-X[l]-p))+
               (i==r-1)*np.maximum(0,f*(X[r]-.5+p)))*inside
        wy=dx*((j==d)*np.maximum(0,f*(Y[d]-.5-q))+
               (j==u-1)*np.maximum(0,f*(.5-Y[u]+q)))*inside
        length=np.sqrt(.5+p*p+q*q)
        blocks=[]
        for z,(a,b) in enumerate(zip(cuts,cuts[1:])):
            R=[]
            for t in (a,(a+b)/2,b):
                wall=t*wx+(1-t)*wy
                prob=np.clip((t-cuts[:-1])*nt,0,1)
                surv=np.where(f[:,None,:]>0,1-prob[None,:,None],prob[None,:,None])
                cap=np.zeros(nt); cap[z]=nt*t*(1-t)
                val=surv*wall[:,None,:]+inside[:,None,:]*(dx*dy)*cap[None,:,None]
                M=np.concatenate([wall[:,None,:],val],axis=1).reshape(-1,n).T
                R.append(M/length)
            blocks.extend([csr_matrix(R[0]),csr_matrix(2*R[1]-(R[0]+R[2])/2),csr_matrix(R[2])])
        return vstack(blocks,format='csr')
    matrices=[flux(p,q) for p,q in axes]
    K=len(axes); L=matrices[0].shape[1]
    # Drop irrelevant options: each direction may use different windows.
    reduced=[]
    for M in matrices:
        Mc=M.tocsc()
        keep=np.flatnonzero(np.diff(Mc.indptr)>0)
        reduced.append(Mc[:,keep])
    J=sum(A.shape[1] for A in reduced)
    obl=hstack([block_diag([-A for A in reduced],format='csr'),
                vstack([eye(H)]*K),csr_matrix((K*H,1))])
    horiz=kron(eye(len(times)),csr_matrix(np.vstack(
        [(j==b).astype(float) for b in range(ny)]+[(i==a).astype(float) for a in range(nx)])))
    marginal=np.concatenate([np.r_[t*np.diff(Y),(1-t)*np.diff(X)] for t in times])
    upper=vstack([obl,hstack([csr_matrix((len(marginal),J)),horiz,-marginal[:,None]])])
    sums=kron(eye(len(times)),np.ones((1,n)))
    total=np.minimum(times,1-times)
    eq=vstack([
        hstack([block_diag([np.ones((1,M.shape[1])) for M in reduced]),csr_matrix((K,H+1))]),
        hstack([csr_matrix((len(times),J)),sums,-total[:,None]])])
    res=linprog(np.r_[np.zeros(J+H),-1.],A_ub=upper,b_ub=np.zeros(upper.shape[0]),
                A_eq=eq,b_eq=np.r_[np.ones(K),np.zeros(len(times))],
                method='highs',options={'time_limit':35})
    if not res.success: return res.message
    demands=res.x[J:-1].reshape(len(times),nx,ny)
    # Detect concentration, to decide where further transverse splits matter.
    mid=demands[nt//2*3]
    support=(res.x[:J]>1e-8).sum()
    return round(-res.fun,8),int(support),np.round(mid/max(mid.max(),1e-12),2).tolist()

menus=[
 [(5/8,3/8),(-.5,-.5),(-.5,.5)],
 [(17/32,15/32),(-.5,-.5),(-.5,.5)],
 [(5/8,3/8),(-3/8,-5/8),(-3/8,5/8)],
 [(7/8,1/8),(-5/8,-3/8),(-5/8,3/8)]]
grids=[[0,.5,1],[0,.25,.5,1],[0,.5,.75,1],
       [0,.25,.5,.75,1],[0,.125,.25,.5,.75,1],list(np.linspace(0,1,6))]
for X in grids:
    for m,axes in enumerate(menus):
        result=solve(X,X,axes)
        print("cuts",X,"menu",m,"factor/support",result[:2] if isinstance(result,tuple) else result,
              "mid-demand" if m==0 else "",result[2] if m==0 and isinstance(result,tuple) else "",
              flush=True)
```
