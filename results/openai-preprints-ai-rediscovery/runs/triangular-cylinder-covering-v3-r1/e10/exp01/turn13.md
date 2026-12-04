```python
import itertools
import numpy as np

# Diameter one, but neither matched edge need attain it. Test all planes
# whose section mass can reach 1/4, and all boundary centers of the
# equal-marginal swept cone with correlation -g. Both tests optimize
# continuous parameters by evaluating vertices and affine crossings.
rng = np.random.default_rng(413)
sgns = list(itertools.product((-1,1), repeat=2))

def envelope(a,b):
    # max over k in [0,1] of min_i (a_i+b_i*k); adding a common convex
    # quadratic does not change the finite set of candidate maximizers.
    d = b[:,0]-b[:,1]
    return np.clip(np.divide(a[:,1]-a[:,0],d,out=np.zeros(len(d)),
                             where=abs(d)>1e-14),0,1)

def planes(p,q,L,e,f):
    N=len(p)
    best=np.full(N,-np.inf)
    for sx,sy in sgns:
        # Project the six prism vertices onto both oblique directions.
        # The plane normal can be scaled to lie in |h|<=1, |a|+|b|<=2.
        # The tests |a|>=e, |b|>=f leave a triangle in each quadrant.
        base=[(sx*e,sy*f),(sx*(2-f),sy*f),(sx*e,sy*(2-e))]
        values=[h+a*p+b*q for h in [-1,1] for a,b in base]
        edges=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
        for signs in sgns:
            v=[u*signs-L for u in values]
            for i,j in edges:
                a=v[i]; b=v[j]-a; k=envelope(a,b)
                best=np.maximum(best,np.min(a+k[:,None]*b,axis=1))
            for u in v:
                best=np.maximum(best,np.min(u,axis=1))
    return best

def cone(p,q,L,g,alpha=1.,beta=1.):
    # alpha+beta=2; require alpha>=e,beta>=f. In transformed centered
    # slope coordinates P=alpha*p, Q=beta*q, a boundary center has
    # (X,Y)=(sx*k,sy*(1-k)). Radius-derivative correction k-alpha/2.
    P,Q=p*alpha,q*beta
    r=g/(alpha*beta)
    def gap(x,y,k):
        return (P-x)**2+2*r*(P-x)*(Q-y)+(Q-y)**2-(1-r*r)*(k-alpha/2)**2-L**2
    best=np.full(len(p),-np.inf)
    for sx,sy in sgns:
        a=gap(0,sy,0); end=gap(sx,0,1)
        quad=(1-sx*sy*r)**2
        b=end-a-quad
        k=envelope(a,b)
        mid=a+b*k[:,None]+quad*k[:,None]**2
        best=np.maximum(best,np.maximum.reduce([u.min(axis=1) for u in (a,mid,end)]))
    return best

def run(G,N=5000):
    e,f,g,l,r,c2=G
    p,q=rng.uniform(-1,1,(2,N,2))*np.exp(rng.uniform(-3,2,(2,N,2)))
    p[:N//3,1]=-p[:N//3,0]+rng.normal(0,.1,N//3)
    q[:N//3,1]=-q[:N//3,0]+rng.normal(0,.1,N//3)
    L=np.sqrt(c2+e*e*p*p+f*f*q*q+2*g*p*q+2*l*p+2*r*q)
    gap=cone(p,q,L,g)
    ix=np.flatnonzero(gap < -1e-10)
    if not len(ix): return 0,0,0,None
    pl=planes(p[ix],q[ix],L[ix],e,f)
    jx=ix[pl < -1e-10]
    if not len(jx): return len(ix),0,0,None
    # Adapt the marginal ratio while retaining exact total mass 1/4.
    v=gap[jx].copy()
    for alpha in np.linspace(e,2-f,17):
        v=np.maximum(v,cone(p[jx],q[jx],L[jx],g,alpha,2-alpha))
    j=v.argmin()
    return len(ix),len(jx),int((v < -1e-10).sum()),(
        v[j],tuple(zip(p[jx[j]],q[jx[j]])),G)
metrics=[]
for e,f in [(.99,.99),(.9,.9),(.6,.6),(.2,.2),(.05,.05),
            (1,.95),(1,.6),(1,.25),(.7,.1)]:
    for s in [0.,.6,-.9]:
        g=e*f*s
        metrics.append((e,f,g,0.,0.,1-(e*e+f*f)/4-abs(g)/2))
while len(metrics)<180:
    e,f=rng.uniform(.02,1,2); g=e*f*rng.uniform(-.99,.99)
    l,r=np.array([e,f])*rng.uniform(-.65,.65,2)
    c2=1-(e*e+f*f)/4-max(i*j*g/2+i*l+j*r for i,j in sgns)
    if c2>(f*f*l*l-2*g*l*r+e*e*r*r)/(e*e*f*f-g*g):
        metrics.append((e,f,g,l,r,c2))
counts=np.zeros(3,dtype=int); misses=[]
for G in metrics:
    a,b,c,z=run(G)
    counts += [a,b,c]
    if c: misses.append(z)
print("metrics, pairs:",len(metrics),5000*len(metrics),
      "missed after unit cone, prism, asymmetric cones:",counts)
for gap,vs,G in sorted(misses,key=lambda row:row[0])[:8]:
    print("uncertified",np.round(gap,8),"slopes",np.round(vs,5),"G",np.round(G,5))
```
