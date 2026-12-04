```python
import itertools
import numpy as np
from scipy.optimize import differential_evolution

# Do not fix the ellipse correlation to the physical scalar product.
# It suffices to dominate two specified line lengths, not the physical
# quadratic form on the whole slope plane. Optimize k continuously.
signs = list(itertools.product((-1, 1), repeat=2))
rng = np.random.default_rng(4519)

def cert(p,q,L2,alpha,r):
    P,Q = alpha*p,(2-alpha)*q
    h = (1-r*r)
    best = np.full(len(p), -np.inf)
    for sx,sy in signs:
        a = P*P+2*r*P*(Q-sy)+(Q-sy)**2-h*(alpha/2)**2-L2
        end = (P-sx)**2+2*r*(P-sx)*Q+Q*Q-h*(1-alpha/2)**2-L2
        curve = (1-r*sx*sy)**2
        b = end-a-curve
        d = b[:,0]-b[:,1]
        k = np.clip(np.divide(a[:,1]-a[:,0],d,out=np.zeros(len(d)),
                              where=abs(d)>1e-14),0,1)
        M = a+b*k[:,None]+curve*k[:,None]**2
        best = np.maximum(best,np.maximum.reduce([v.min(axis=1) for v in (a,M,end)]))
    return best

def make_metrics():
    out = []
    for e,f in [(1,1),(1,.99),(1,.75),(1,.35),(.7,.1),(.98,.02),
                (.5,.5),(.1,.1),(.75,.4)]:
        for corr in (0,-.8,.9):
            g=e*f*corr
            out.append((e,f,g,0,0,1-(e*e+f*f)/4-abs(g)/2))
    while len(out)<130:
        e,f=rng.uniform(.015,1,2)
        g=e*f*rng.uniform(-.98,.98)
        l,r=rng.uniform(-.55,.55,2)*[e,f]
        c=1-(e*e+f*f)/4-max(i*j*g/2+i*l+j*r for i,j in signs)
        if c>(f*f*l*l-2*g*l*r+e*e*r*r)/(e*e*f*f-g*g):
            out.append((e,f,g,l,r,c))
    return out

counts=np.zeros(4,dtype=int)
misses=[]
for G in make_metrics():
    e,f,g,l,r,c=G
    n=8192
    p,q=rng.uniform(-1,1,(2,n,2))*np.exp(rng.uniform(-2.5,2,(2,n,2)))
    p[:n//2,1]=-p[:n//2,0]+rng.normal(0,.1,n//2)
    q[:n//2,1]=-q[:n//2,0]+rng.normal(0,.1,n//2)
    L2=c+e*e*p*p+f*f*q*q+2*g*p*q+2*l*p+2*r*q
    z=cert(p,q,L2,1,g)
    ix=np.flatnonzero(z < -1e-9)
    counts[0]+=len(ix)
    for stage,params in enumerate([
        [(a,g/(a*(2-a))) for a in np.linspace(e,2-f,11)],
        [(a,s) for a in (e,1,2-f) for s in np.linspace(-1,1,17)],
        [(a,s) for a in np.linspace(e,2-f,11) for s in np.linspace(-1,1,41)]
    ],1):
        for a,s in params:
            if not len(ix): break
            v=cert(p[ix],q[ix],L2[ix],a,s)
            z[ix]=np.maximum(z[ix],v)
            ix=ix[z[ix]<-1e-9]
        counts[stage]+=len(ix)
    for j in sorted(ix,key=lambda i:z[i])[:3]:
        def objective(x):
            return -cert(p[j:j+1],q[j:j+1],L2[j:j+1],x[0],x[1])[0]
        opt=differential_evolution(objective,[(e,2-f),(-1,1)],seed=19,
                                   tol=1e-7,popsize=7,maxiter=45)
        val=max(z[j],-opt.fun)
        if val < -1e-8: misses.append((val,G,p[j].tolist(),q[j].tolist()))
print("pairs",130*8192,"uncertified after fixed, asymmetric, free endpoint, free grid:",
      list(map(int,counts)))
for val,G,p,q in sorted(misses)[:10]:
    print("optimized squared gap",round(val,8),"G",np.round(G,6),
          "slopes",np.round(np.transpose([p,q]),6))
```
