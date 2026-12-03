```python
from itertools import combinations
from collections import Counter
import numpy as np

rng = np.random.default_rng(413159)
idx = np.arange(15)
A = ((4 <= (idx[:,None]-idx)%15) & ((idx[:,None]-idx)%15 <= 11)).astype(np.int64)
ii,jj = np.triu_indices(15)
mult = np.where(ii==jj,1,2)
common = (A[ii]*A[jj]).T.copy()
stats = {}
joint = []
near = []
new_examples = {}

def margin(n,p,t3,t4,u,v):
    # Numerator/denominator of (4n²/9 - p + L²/D)/n² at r=u/v.
    ell = max(0,u**3-t3*v**3)
    d = (t4*v**4-u**4)*v*v
    if d <= 0:
        return None
    return (9*ell**2-(9*p-4*n*n)*d, 9*d*n*n)

def check(label,X):
    s = stats.setdefault(label,Counter())
    n = X.sum(1)
    assert np.all((n>0)&(n<1200))
    deg = X@A
    inc = X*deg
    p = inc.sum(1)
    e = (inc+np.roll(inc,-1,1)+np.roll(inc,-2,1)).min(1)
    # F is decreasing on 0 <= e <= n²/4, so min(e) gives the best cut.
    f = 4*n*n*(4*n*n-6*p-6*e)+81*e*e
    s["sample"] += len(X)
    s["full support"] += np.all(X>0,axis=1).sum().item()
    sel = (f<0)&(9*p>4*n*n)
    if not sel.any():
        return
    X,n,p,f,deg,inc = (z[sel] for z in (X,n,p,f,deg,inc))
    c = X@common
    pair = X[:,ii]*X[:,jj]
    t3 = (pair*c)@(mult*A[ii,jj])
    t4 = (pair*c*c)@mult
    u0 = (inc*(inc@A)).sum(1)
    v0 = (inc*deg).sum(1)
    refine = []
    for h in range(len(n)):
        if not t3[h]:
            s["triangle-free cut failures"] += 1
            continue
        s["omega3 all cuts fail"] += 1
        if X[h].min()>0:
            s["full support all cuts fail"] += 1
        N,P,T,U = map(int,(n[h],p[h],t3[h],t4[h]))
        for tag,u,v in (("mean degree",P,N),("degree-vector Rayleigh",int(u0[h]),int(v0[h]))):
            m = margin(N,P,T,U,u,v)
            if m and m[0]>=0:
                s["certified: "+tag] += 1
                break
        else:
            refine.append(h)
    if not refine:
        return
    Xr=X[refine]
    root=np.sqrt(Xr)
    eig,V=np.linalg.eigh(root[:,:,None]*A*root[:,None,:])
    for g,h in enumerate(refine):
        N,P,T,U = map(int,(n[h],p[h],t3[h],t4[h]))
        w = tuple(map(int,X[h]))
        # Floating point only proposes a vector; both bounds use integers.
        y = np.abs(V[g,:,-1])/np.sqrt(np.maximum(Xr[g],1))
        y = [max(1,int(round(10**10*z/y.max()))) for z in y]
        wy=[a*b for a,b in zip(w,y)]
        qy=[sum(wy[(i+j)%15] for j in range(4,12)) for i in range(15)]
        u=sum(a*b for a,b in zip(wy,qy))
        v=sum(a*b for a,b in zip(wy,y))
        m=margin(N,P,T,U,u,v)
        if m and m[0]>=0:
            s["certified: refined Rayleigh"] += 1
            if label not in new_examples:
                new_examples[label]=(w,u,v,int(f[h]))
            continue
        # Collatz upper bound on the positive support distinguishes true
        # failures of the moment test from insufficient lower bounds.
        u,v=0,1
        for a,b,z in zip(qy,y,w):
            if z and a*v>u*b:
                u,v=a,b
        m2=margin(N,P,T,U,u,v)
        tag="joint certified" if m2 and m2[0]<0 else "joint unresolved"
        s[tag] += 1
        item=(float(np.maximum(eig[g],0)@np.maximum(eig[g],0)/N**2),
              w,tag,N,P,T,U,int(f[h]))
        joint.append(item)
        if len(joint)>80:
            joint.sort(reverse=True)
            del joint[40:]

def integerize(W,N):
    W=W/W.sum(1,keepdims=True)
    return np.rint(W*N).astype(np.int64)

for T in [(0,5,10),(0,4,8),(0,4,9)]:
    adjacent=A[:,T]
    groups=[np.flatnonzero((adjacent.sum(1)==2)&(adjacent[:,a]==0)) for a in range(3)]
    bad=np.flatnonzero(adjacent.sum(1)<2)
    for it in range(180):
        b=512
        W=np.zeros((b,15))
        mass=np.exp(rng.normal(size=(b,3))*10**rng.uniform(-4,-.15,(b,1)))
        mass/=mass.sum(1,keepdims=True)
        for a,G in enumerate(groups):
            z=rng.gamma(rng.uniform(.25,2,(b,1)),size=(b,len(G)))
            z/=z.sum(1,keepdims=True)
            frac=10**rng.uniform(-2.2,.0,(b,1))
            W[:,G]=mass[:,a:a+1]*frac*z
            W[:,T[a]]+=mass[:,a]*(1-frac[:,0])
        if len(bad) and it%3:
            z=rng.gamma(.7,size=(b,len(bad)))
            eps=10**rng.uniform(-4,-.7,(b,1))
            W[:,bad]=eps*z/z.sum(1,keepdims=True)
        X=integerize(W,900)
        if it%3==2:
            X=np.maximum(X,1)
        check("triangle gaps "+str(T),X)

for it in range(160):
    b=512
    a=rng.uniform(-1.3,1.2,(b,1))
    W=rng.gamma(10**a,size=(b,15))
    X=integerize(W,900)
    if it%2:
        X=np.maximum(X,1)
    check("unrestricted",X)

print("Exact counts:")
for label,s in stats.items():
    print(label,dict(s))
print("Sample vectors requiring the refined lower bound:",new_examples)
print("Joint/unresolved examples ordered by numerical s+/n² (for root isolation next):")
for row in sorted(set(joint),reverse=True)[:12]:
    print(row)
```
