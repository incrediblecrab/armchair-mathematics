```python
import numpy as np
from itertools import product

# A continuous certificate not restricted to grid masks. In centered
# coordinates let R=(1-t)/2, X=x, Y=y-s*(t-1/2), s=+-1. Use on T the
# density 1/(pi*sqrt(F)) where positive, with
# F=(1-rho^2)*R^2-X^2+2*rho*X*Y-Y^2, |rho|<1.
# At fixed t, the full ellipse has both coordinate marginals equal to
# one on their support intervals (integrate the completed square).
# Its x support is exactly the x span of T. Its y support contains the
# y span for t<=1/2, and is contained in it for t>=1/2: in fact the
# intervals share one endpoint. Clipping thus gives mass min(t,1-t).
# The oblique line integral is <=1/sqrt(Q), by completing the square
# in t. Q=p^2-2*rho*p*(q-s)+(q-s)^2-(1-rho^2)/4.
# Swapping x and y and reversing t gives the other cone orientation.
# Search for pairs that evade ALL these certificates, not only planes.

rng=np.random.default_rng(20261203)

def solve(p,q,G):
    g,l,r,c2=G
    L2=p*p+q*q+2*g*p*q+2*l*p+2*r*q+c2
    best=np.full(len(p),-np.inf)
    # Plane including arbitrary k. The maximum minimum of the two squared
    # gaps on [-1,1] occurs at an endpoint or where the quadratics agree.
    for sign in (-1,1):
        a=q-sign*p
        delta=a[:,0]-a[:,1]
        k=np.divide(a[:,0]**2-a[:,1]**2-L2[:,0]+L2[:,1],2*delta,
                    out=np.zeros(len(p)),where=np.abs(delta)>1e-14)
        for v in [-np.ones(len(p)),np.ones(len(p)),np.clip(k,-1,1)]:
            best=np.maximum(best,np.min((a-v[:,None])**2-L2,axis=1))
    planes=best.copy()
    # Both cone quadratics in rho have leading term 1/4. Their lower
    # envelope therefore reaches its maximum at +-1 or their crossing.
    for x,y in [(p,q),(q,p)]:
        for s in (-1,1):
            b=-2*x*(y-s)
            a=x*x+(y-s)**2-.25-L2
            d=b[:,0]-b[:,1]
            k=np.divide(a[:,1]-a[:,0],d,out=np.zeros(len(p)),where=np.abs(d)>1e-14)
            for v in [-np.ones(len(p)),np.ones(len(p)),np.clip(k,-1,1)]:
                best=np.maximum(best,np.min(a+b*v[:,None]+.25*v[:,None]**2,axis=1))
    return planes,best

metrics=[(0.,0.,0.,.5)]
while len(metrics)<20:
    g,l,r=rng.uniform(-1,1),*rng.uniform(-.45,.45,2)
    c2=.5-max(i*j*g/2+i*l+j*r for i,j in product((-1,1),repeat=2))
    if c2>(l*l-2*g*l*r+r*r)/(1-g*g)+1e-5:
        metrics.append((g,l,r,c2))
N=120000
p,q=rng.uniform(-1,1,(2,N,2))*np.exp(rng.uniform(-2,3,(2,N,2)))
# Give near-antipodal pairs and pairs near the alternative edge matching
# substantial weight. Search continuous cone parameters exactly up to
# floating arithmetic, rather than via an angular grid.
p[:N//3,1]=-p[:N//3,0]+rng.normal(0,.15,N//3)
q[:N//3,1]=-q[:N//3,0]+rng.normal(0,.15,N//3)
p[N//3:N//2]=[.5,-.5]+rng.normal(0,.08,(N//2-N//3,2))
q[N//3:N//2]=[.5,-.5]+rng.normal(0,.08,(N//2-N//3,2))
examples=[]
for G in metrics:
    a,b=solve(p,q,G)
    j=int(np.argmin(b))
    print("G",np.round(G,4),"missed by planes, then cones:",int((a < -1e-9).sum()),
          int((b < -1e-9).sum()),"worst squared gap",round(b[j],9))
    if b[j]<-1e-8: examples.append((b[j],p[j],q[j],G))
for gap,P,Q,G in sorted(examples,key=lambda e:e[0])[:5]:
    print("unresolved pair",list(zip(P,Q)),"metric",G,"gap",gap)
```
