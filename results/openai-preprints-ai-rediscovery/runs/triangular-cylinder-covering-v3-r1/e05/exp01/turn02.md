```python
import numpy as np
from scipy.optimize import differential_evolution

# Midpoint quadrature is only a search score; re-score winners on a finer grid.
def score(R,S,N):
    t = (-1+(np.arange(N)+0.5)*2/N)[None,:]
    lens = []
    for j,sgn in [(0,1),(3,-1)]:
        M = (1+sgn*t)/2
        lo,hi = [],[]
        for Z in (R,S):
            center = Z[:,j,None]+Z[:,j+1,None]*t
            lo.append(np.maximum(-M,center-Z[:,j+2,None]/2))
            hi.append(np.minimum(M,center+Z[:,j+2,None]/2))
        a,b = [np.maximum(h-l,0) for h,l in zip(hi,lo)]
        k = np.maximum(0,np.minimum(*hi)-np.maximum(*lo))
        lens.append((a,b,k,a+b-k))
    (a,b,k,u),(c,d,l,v) = lens
    D = 2*np.maximum(np.maximum(np.maximum(a+c,b+d),np.maximum(u+l,k+v))-1-abs(t),0).mean(axis=1)
    C = sum(Z[:,2]*Z[:,5]/np.sqrt(.5+Z[:,1]**2+Z[:,4]**2) for Z in (R,S))
    return D/C

def arrays(X,kind):
    R=X[:6].T.copy()
    if kind=='general':
        S=X[6:].T.copy()
    elif kind=='y-tracked':
        # Two long-coordinate outer endpoints on the slice or inset by a variable offset.
        S=X[6:].T.copy()
        R[:,3]=(R[:,5]-1)/2+R[:,3]
        S[:,3]=(1-S[:,5])/2+S[:,3]
        R[:,4]+=.5
        S[:,4]-=.5
    elif kind.startswith('flip'):
        i,j=map(int,kind.split(':')[1:])
        S=R*np.array([i,i,1,j,j,1])
    else:
        i,j=map(int,kind.split(':')[1:])
        S=R[:,[3,4,5,0,1,2]]*np.array([i,-i,1,j,-j,1])
    return R,S

bounds=[(-.85,.85),(-3,3),(.04,1.8),(-.85,.85),(-3,3),(.04,1.8)]
for kind in ['flip:-1:1','flip:-1:-1','swap:1:1','swap:1:-1','y-tracked','general']:
    bs=bounds*(2 if kind in ('general','y-tracked') else 1)
    best=(0,None)
    for seed in range(3):
        def obj(X):
            return -score(*arrays(np.atleast_2d(X) if X.ndim==2 else X[:,None],kind),65)
        opt=differential_evolution(obj,bs,seed=seed,vectorized=True,updating='deferred',
                                   maxiter=155,popsize=7,tol=2e-6,polish=False)
        R,S=arrays(opt.x[:,None],kind)
        v=score(R,S,4096)[0]
        if v>best[0]: best=(v,np.vstack((R,S)))
    print(kind,'D/C',round(best[0],8),'rects',best[1].round(5).tolist())
```
