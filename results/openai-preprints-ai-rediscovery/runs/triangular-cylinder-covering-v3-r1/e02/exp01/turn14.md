```python
from itertools import product, combinations
import numpy as np
from math import sqrt
from scipy.optimize import minimize

X=np.vstack((np.eye(3),-np.eye(3)))
F=np.array([[1,i,j] for i,j in product([-1,1],repeat=2)])
def section_data(X,F,n):
    n=np.asarray(n,dtype=float); n=n/np.linalg.norm(n)
    H=X@n
    S=np.unique(H)
    d=np.linalg.norm(np.cross(F,n),axis=1)
    V=(X@F[d>1e-12].T)/d[d>1e-12]
    rows=[]
    for a,b in zip(S,S[1:]):
        if b-a<1e-14:continue
        i,j=np.where((H[:,None]<=a)&(H[None,:]>=b))
        def width(t):
            return np.ptp(V[i]+((t-H[i])/(H[j]-H[i]))[:,None]*(V[j]-V[i]),axis=0)
        A,B=width(a),width(b)
        knots=[0.,1.]
        for k,l in combinations(range(len(A)),2):
            u,v=A[k]-A[l],B[k]-B[l]
            if u*v<0:knots.append(u/(u-v))
        knots=sorted(set(knots))
        p=sum((r-l)*np.min(A+(l+r)/2*(B-A)) for l,r in zip(knots,knots[1:]))
        rows.append((a,b,min(A),min(B),p))
    return np.array(rows)
def values(x,n):
    s=section_data(x,F,n)
    length=s[:,1]-s[:,0]
    return np.array([length@s[:,4], length@((s[:,2]+s[:,3])/2)])/sqrt(2)
for n in [[1,0,0],[1,1,0],[1,1,1],[4,2,1],[5,4,0],[7,1,1],[7,7,1]]:
    print(n, values(X,n),section_data(X,F,n).round(5).tolist())
rows=[]
for b in np.linspace(0,1,46):
    for c in np.linspace(0,b,33):
        n=[1,b,c]
        v=values(X,n)
        rows.append((v[0],v[1],b,c))
print("lowest exact envelope sampled",min(rows))
print("lowest knot-interpolation bound sampled",min(rows,key=lambda x:x[1]))

# Benchmark and any cut removing only one vertex without reaching its
# edge midpoints retain the same 3/4-truncated model: the three other
# vertices and all three adjacent edge midpoints of the removed vertex.
T=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
Y=np.vstack((T[1:],(T[0]+T[1:])/2))
rng=np.random.default_rng(140)
for frac in [.5,.25,.125,1/12]:
    Y=np.vstack((T[1:],(1-frac)*T[0]+frac*T[1:]))
    best=(np.inf,None); low=(np.inf,None)
    dirs=np.vstack((np.eye(3),T,F,rng.normal(size=(500,3))))
    for n in dirs:
        s=section_data(Y,T,n)
        dt=s[:,1]-s[:,0]
        v=dt@s[:,4]/sqrt(2); bound=dt@((s[:,2]+s[:,3])/2)/sqrt(2)
        if v<best[0]:best=v,n
        if bound<low[0]:low=bound,n
    print("truncation",frac,"actual",best,"knot bound",low)
```
