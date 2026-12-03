```python
import numpy as np
rng = np.random.default_rng(41310)

# If L2=L3 all the cells contain complete 23-edge fibers. On the
# (x,y)=(lambda0,lambda1) quotient their height is H=1-x-y. Integrating
# 1+1_O over a fiber gives W=H+1_{x,y<=1/2} min(H,1-H).
# Every nonvertical facet-cross axis lies in lambda2=0 or lambda3=0
# as a vector. Test a uniform certificate for every such fiber-complete
# cell, not just for finitely many scores. On one quotient line, extend
# the tested set to its convex hull segment (W>=0, H is affine).
# Its shadow height along a face-parallel axis is max H, in coordinates
# (transverse quotient coordinate,lambda3). Normalize directional tv=1.
def trial(p,q):
    h=p[:,2]
    delta=q-p
    length=np.max(np.abs(delta),axis=1)
    # exact piecewise linear trapezoid integration, apart from roundoff
    knots=np.sort(np.clip(np.column_stack((np.zeros(len(p)),np.ones(len(p)),
             (.5-p)/np.where(delta!=0,delta,1e-300))),0,1),axis=1)
    mid=(knots[:,:-1]+knots[:,1:])/2
    pts=p[:,None,:]+mid[:,:,None]*delta[:,None,:]
    x,y,H=pts.transpose(2,0,1)
    W=H+((x<=.5)&(y<=.5))*np.minimum(H,1-H)
    integral=length*np.sum(np.diff(knots)*W,axis=1)
    M=np.maximum(h,q[:,2])
    return np.divide(integral,M,out=np.zeros_like(M),where=M>0)

best=(-1.,)
for j in range(120):
    B=4000
    p,q=rng.dirichlet(np.ones(3)*(.3 if j%2 else 1),size=(2,B))
    if j%4 in (0,1):
        for a in [p,q]:
            idx=rng.integers(3,size=B)
            a[np.arange(B),idx]=0
            a/=a.sum(axis=1,keepdims=True)
    if j%4==2:
        # parallel or nearly parallel to a quotient edge
        h=rng.uniform(size=B)
        p=np.array([0*h,1-h,h]).T
        k=np.clip(h+rng.normal(0,.025,B),0,1)
        q=np.array([1-k,0*k,k]).T
    r=trial(p,q)
    k=r.argmax()
    if r[k]>best[0]: best=(r[k],p[k].tolist(),q[k].tolist())
print("max tested integral/max H, endpoints (x,y,H):",best)
```

