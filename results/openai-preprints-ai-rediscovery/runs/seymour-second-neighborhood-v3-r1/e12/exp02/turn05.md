```python
import numpy as np
from itertools import combinations
from fractions import Fraction as Q
from scipy.optimize import linprog
from collections import Counter
import time

rng = np.random.default_rng(864305)
def signed(A):
    return A - ((A @ A > 0) & (A == 0)).astype(int)
def strong(A):
    C = (A + np.eye(len(A))) > 0
    for _ in range((len(A)-1).bit_length()):
        C = C @ C
    return C.all()
def rat(v):
    return np.array([Q(float(x)).limit_denominator(100000) for x in v],dtype=object)
def tup(v):
    return tuple(map(str,v))
def lp(c,U,h,E=None,b=None):
    return linprog(c,A_ub=U,b_ub=h,A_eq=E,b_eq=b,method='highs')
def inspect(A):
    # A full circulation dual on H suffices at every D for which all duals
    # have positive normalizer: inflow to D from outside is at most y(T).
    n=len(A)
    N=signed(A)
    tails,heads=np.nonzero(A)
    I=np.eye(n,dtype=int)
    out,inc=I[:,tails],I[:,heads]
    m=len(tails)
    # First try cheap candidate cycles; failure does not certify anything.
    for i,j in zip(tails,heads):
        ks=np.flatnonzero(A[j]*A[:,i])
        if len(ks) and np.any(np.max(N[i]+N[j]+N[ks],axis=1)<=0):
            return "triangle"
    circ=lp(np.zeros(m),N.T@out,np.zeros(n),
            np.vstack((out-inc,np.ones(m))),np.r_[np.zeros(n),1])
    if circ.success:
        return "other circulation"
    assert circ.status==2
    # Search all predecessor sets, keeping nontrivial deficiencies separately.
    stats["no circulation"]+=1
    masks = list(range(1,2**n-1)) if n<=11 else rng.integers(1,2**n-1,3000)
    rng.shuffle(masks)
    for mask in masks:
        D=((int(mask)>>np.arange(n))&1).astype(int)
        T=(1-D)*((A@D)>0)
        c=D-T
        pick=np.flatnonzero(D[tails]*D[heads])
        m=len(pick)
        eq=np.r_[c,np.zeros(m,int)]
        B=np.block([[N.T,np.zeros((n,m),int)],[-I,out[:,pick]],[-I,inc[:,pick]]])
        obj=np.r_[np.zeros(n,int),-np.ones(m,int)]
        loc=lp(obj,B,np.zeros(3*n),eq[None,:],[1])
        if not loc.success or -loc.fun>=1-1e-8:
            continue
        sep=lp(np.ones(n+1),-np.column_stack((N,c)),-np.ones(n))
        y,f=np.split(rat(loc.x),[n])
        z,a,b=np.split(-rat(loc.ineqlin.marginals),[n,2*n])
        lam=-rat(loc.eqlin.marginals)[0]
        assert min(y)>=0 and all(f>=0) and all(N.T@y<=0) and c@y==1
        assert all(out[:,pick]@f<=y) and all(inc[:,pick]@f<=y)
        assert all(z>=0) and all(a>=0) and all(b>=0) and all(N@z+lam*c>=a+b)
        assert all(a[tails[pick]]+b[heads[pick]]>=1) and sum(f)==lam<1
        sepq=None
        if sep.success:
            sepq=rat(sep.x)
            assert all(sepq>=0) and all(N@sepq[:n]+c*sepq[n]>=1)
        key=bool(sep.success),bool(m),bool(lam>0)
        data=(n,[(int(i),int(j)) for i,j in zip(tails,heads)],
              D.nonzero()[0].tolist(),T.nonzero()[0].tolist(),str(lam),tup(y),
              [(int(tails[k]),int(heads[k]),str(v)) for k,v in zip(pick,f) if v],
              tup(z),tup(a),tup(b),None if sepq is None else tup(sepq))
        if key not in hits or (n,len(tails))<(hits[key][0],len(hits[key][1])):
            hits[key]=data
        if all(key):
            return "strong internal obstruction"
        if time.monotonic()>deadline:
            break
    return "screened no-circulation graph"

deadline=time.monotonic()+234
hits={}
stats=Counter()
for it in range(200000):
    if time.monotonic()>deadline:
        break
    n=int(rng.integers(5,15))
    mode=it%6
    i,j=np.triu_indices(n,1)
    if mode==0:
        present=rng.uniform(.25,1)
        forward=rng.uniform(.82,1)
    elif mode==1:
        present=rng.uniform(.35,.9)
        forward=.5
    elif mode==2:
        labels=rng.integers(0,3,n)
        present=np.where(labels[i]==labels[j],rng.uniform(.1,.8),rng.uniform(.6,1))
        forward=np.where(labels[i]==labels[j],.5,np.where((labels[j]-labels[i])%3==1,.95,.05))
    elif mode==3:
        # Chain of overlapping dense blocks with few long return edges.
        present=np.where(j-i<=n//2,rng.uniform(.75,1),rng.uniform(.05,.4))
        forward=np.where(j-i<=n//2,.9,.18)
    elif mode==4:
        present=np.where(j-i<=2,.95,rng.uniform(.04,.3))
        forward=.5
    else:
        present=rng.uniform(.65,1)
        forward=rng.uniform(.55,.9)
    A=np.zeros((n,n),int)
    on=rng.random(len(i))<present
    fwd=rng.random(len(i))<forward
    A[i,j]=on&fwd
    A[j,i]=on&~fwd
    if mode in (0,4) and rng.random()<.7:
        u=np.arange(n)
        v=(u+1)%n
        A[v,u]=0
        A[u,v]=1
    if strong(A):
        stats[inspect(A)]+=1
    if (True,True,True) in hits:
        break
print("Discovery counts",dict(stats),"draws",it+1)
print("Certificates: keys = all-duals-separated, internal-arc, strictly-positive-optimum.")
for key,val in sorted(hits.items()):
    print(key,"n, H arcs, D, T, optimum, y, flow, z, a, b, all-dual separator =",val)
```
