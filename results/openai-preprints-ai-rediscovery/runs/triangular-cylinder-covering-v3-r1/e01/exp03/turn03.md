```python
import itertools as it
import math
import numpy as np

# Probe whether the exact finite-box result persists under varying the cut
# continuously, including cuts constrained to pass through a vertex or edge.
V = np.array([v for v in it.product((-1,1), repeat=3) if math.prod(v)==1],float)
rng = np.random.default_rng(20261202)
def unit(A):
    return A / np.linalg.norm(A,axis=-1,keepdims=True)
E = unit(np.array([v for v in it.product(range(-3,4), repeat=3)
                   if math.gcd(*v)==1 and next(x for x in v if x)>0],float))
Er = unit(rng.normal(size=(64,3)))
def clip(n,k):
    d=V@n-k
    X=[v for v,a in zip(V,d) if a<=1e-12]
    for i,j in it.combinations(range(4),2):
        if min(d[i],d[j]) < -1e-12 and max(d[i],d[j]) > 1e-12:
            X.append((d[j]*V[i]-d[i]*V[j])/(d[j]-d[i]))
    return np.array(X)

def Fbatch(X,N,E):
    # Axes E are normalized, so h is true height and the transverse
    # normalization factor for a facet normal n is |e cross n|.
    h=E@X.T
    z=np.sort(h,axis=1)
    y=X@N.T
    i,j=np.triu_indices(len(X))
    dh=h[:,j]-h[:,i]
    t=np.divide(z[:,:,None]-h[:,None,i],dh[:,None,:],
                out=np.zeros((len(E),len(X),len(i))),where=dh[:,None,:]!=0)
    good=(z[:,:,None]>=np.minimum(h[:,None,i],h[:,None,j])) & (
          z[:,:,None]<=np.maximum(h[:,None,i],h[:,None,j]))
    vals=y[i]+t[:,:,:,None]*(y[j]-y[i])
    w=(np.max(np.where(good[:,:,:,None],vals,-np.inf),axis=2)-
       np.min(np.where(good[:,:,:,None],vals,np.inf),axis=2))
    norm=np.linalg.norm(np.cross(E[:,None,:],N[None,:,:]),axis=2)
    w=np.divide(w,norm[:,None,:],out=np.full_like(w,100.),where=norm[:,None,:]>1e-12)
    a,b=w[:,:-1],w[:,1:]
    i,j=np.triu_indices(len(N),1)
    d,D=a[:,:,i]-a[:,:,j],b[:,:,i]-b[:,:,j]
    cross=np.divide(d,d-D,out=np.zeros_like(d),where=d*D<0)
    knots=np.sort(np.concatenate([np.zeros_like(cross[:,:,:1]),cross,
                                  np.ones_like(cross[:,:,:1])],axis=2),axis=2)
    f=np.min(a[:,:,None,:]+knots[:,:,:,None]*(b-a)[:,:,None,:],axis=3)
    return np.sum(np.diff(z,axis=1)*np.sum(np.diff(knots,axis=2)*
                                         (f[:,:,:-1]+f[:,:,1:])/2,axis=2),axis=1)

def best(n,k):
    N=np.vstack([V,n])
    X=clip(n,k)
    Y=clip(-n,-k)
    # Include slice normals exactly at combinatorial degeneracies:
    # facet normals, chord directions and normals to vertex triples.
    cand=[]
    for Z in (X,Y):
        cand.extend(a-b for a,b in it.combinations(Z,2))
        cand.extend(np.cross(a-c,b-c) for a,b,c in it.combinations(Z,3))
    cand=np.array(cand)
    cand=unit(cand[np.linalg.norm(cand,axis=1)>1e-10])
    A=np.vstack([E,Er,unit(N),cand])
    p,q=Fbatch(X,N,A),Fbatch(Y,N,A)
    i,j=np.argmin(p),np.argmin(q)
    return (p[i]+q[j])/math.sqrt(2),A[i],A[j]

print("uncut consistency:",Fbatch(V,V,np.eye(3))/math.sqrt(2))
for kind in ("general","vertex","edge","near_equal","vertex_cap"):
    worst=10.
    num=ties=0
    for _ in range(180):
        n=unit(rng.normal(size=3))
        if kind=="edge":
            d=V[1]-V[0]
            n=unit(n-(n@d)/(d@d)*d)
        if kind=="near_equal":
            n0,k0=[((1,0,0),0),((1,0,0),.5),((2,1,1),-1.5),
                   ((2,1,1),-1)][rng.integers(4)]
            eps=10**rng.uniform(-4,-.3)
            n1=np.array(n0)+eps*n
            k=(k0+eps*rng.uniform(-1,1))/np.linalg.norm(n1)
            n=unit(n1)
        h=np.sort(V@n)
        if kind=="general": k=rng.uniform(h[0],h[-1])
        if kind in ("vertex","edge"): k=V[0]@n
        if kind=="vertex_cap": k=h[0]+(h[1]-h[0])*10**rng.uniform(-2.5,-.05)
        if not h[0]+1e-7<k<h[-1]-1e-7: continue
        val,e,f=best(n,k)
        num+=1
        ties+=abs(val-1)<1e-9
        if val<worst: worst,rec=val,(n.copy(),k,e.copy(),f.copy())
        if val<1-1e-9:
            print("candidate:",kind,val,rec,flush=True)
            break
    print(kind,"samples",num,"ties at 1e-9",ties,"best ratio",worst,
          "cut and directions",rec,flush=True)
```
