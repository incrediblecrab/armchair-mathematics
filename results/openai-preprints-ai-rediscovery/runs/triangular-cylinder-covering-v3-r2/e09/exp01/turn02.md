```python
import numpy as np
from scipy.optimize import differential_evolution

# W = conv(T(l), T(k)), where T(l)={b_i>=l_i} in barycentric coordinates.
# Use the largest intersection of a slice triangle and T((1-s)*l+s*k).
# The best s occurs at 0, 1, or one of the three coordinate crossings.
t = (np.arange(32)+0.5)/32
def run(X, details=False):
    X = np.atleast_2d(X.T)
    h, a, b, neg, pj, size, l0, l1, size2, k0, k1 = X.T
    O = np.stack((a, (1-a)*b, (1-a)*(1-b)), axis=1)
    p = np.stack((-neg, pj, 1+neg-pj), axis=1)
    q = (O-(1-h[:,None])*p)/h[:,None]
    F = 1+np.maximum(-p,0).sum(1)+np.maximum(-q,0).sum(1)
    l = np.stack((l0,l1,1-size-l0-l1),axis=1)
    k = np.stack((k0,k1,1-size2-k0-k1),axis=1)
    d = k-l
    # In a linear sweep each outward edge adds a trapezoid of mean edge scale.
    U = size**2 + (size+size2)*np.maximum(-d,0).sum(1)
    def residual(p):
        z = t[None,:,None]*p[:,None,:]-l[:,None,:]
        s = np.clip(z/np.where(d==0,1,d)[:,None,:],0,1)
        def val(s):
            return 1-np.maximum(z,s[:,:,None]*d[:,None,:]).sum(2)-l.sum(1)[:,None]
        lo = 1-np.maximum(z,0).sum(2)-l.sum(1)[:,None]
        hi = 1-np.maximum(z,d[:,None,:]).sum(2)-l.sum(1)[:,None]
        best = np.maximum(0,np.maximum(lo,hi))
        for i in range(3):
            best = np.maximum(best,val(s[:,:,i]))
        return best.mean(1)
    S = 1-2*(h*residual(p)+(1-h)*residual(q))
    return (S,U,F,p,q) if details else S+U/F

for n,low in enumerate((0.05,0.3,1.0,0.3)):
    bounds = [(0.04,0.98),(0,1),(0,1),(low,3),(-1,4),
              (0,1),(-1.5,1.5),(-1.5,1.5),(0,1),(-1.5,1.5),(-1.5,1.5)]
    opt = differential_evolution(run,bounds,vectorized=True,updating='deferred',
        popsize=7,maxiter=180,seed=490+n,polish=False,tol=2e-6)
    S,U,F,p,q = run(opt.x, True)
    print("approx fraction, side, footprint, shadow, params:",
          np.round([opt.fun,S.item(),U.item(),F.item()],7),np.round(opt.x,4))
```
