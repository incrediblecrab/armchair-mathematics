```python
from math import comb,log
from functools import lru_cache
import numpy as np
from random import Random
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def rec(A):
    r=len(A);h=[0]*r;f=[0]*(r+1)
    for k,row in enumerate(A):
        sg=(-1)**(r-k+1)
        for i,v in enumerate(row):
            for j in range(r-k):h[i+j]+=sg*v
            f[r-k+i]+=sg*v
    for i,b in enumerate(h):f[i]+=b
    return tuple(f),tuple(h)
@lru_cache(None)
def boolean(j):
    if not j:return (1,)
    return rec([[C(j,k)*v for v in boolean(k)] for k in range(j)])[0]
@lru_cache(None)
def circuit(a,t):
    # Rank-(a-1) circuit plus t coloops (allow loops for a=1).
    if a==1:return boolean(t)
    r=a-1+t;A=[[0]*(k+1) for k in range(r)]
    for i in range(a):
        for j in range(t+1):
            k=i+j
            if k==r:continue
            u=C(t,j)*(C(a,i) if i<a-1 else 1)
            for l,b in enumerate(boolean(k) if i<a-1 else circuit(a,j)):A[k][l]+=u*b
    return rec(A)[0]
@lru_cache(None)
def formal(r,n,a):
    # Gamma times C(n-a,n-r-1) for the dual of a hypothetical equiblock paving.
    h=n-r-1;v=C(n-a,h);w=C(n,h)
    A=[]
    for k in range(r):
        bad=C(n-a,k-a)+a*C(n-a,k+1-a)
        arr=[(v*C(n,k)-w*bad)*b for b in boolean(k)]
        if k+1>=a:
            z=w*C(n-a,k+1-a)
            for j,b in enumerate(circuit(a,k+1-a)):arr[j]+=z*b
        A.append(arr)
    _,H=rec(A);g=[]
    for i in range((r-1)//2+1):
        g.append(H[i]-sum(b*C(r-1-2*j,i-j) for j,b in enumerate(g)))
    return g
def check(g):
    if min(g)<=0:return -2
    l=np.array([log(v) for v in g]);l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(a.imag)>abs(a)*1e-5 for a in z):return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(1,);cnt=0;bad=0;examples=[]
rng=Random(519)
for r in range(5,37):
    for n in [r+2,r+3,r+5,r+10,r+100]:
        for it in range(30):
            # Two large hyperplanes must meet in at most s-2,
            # hence in equal-block case a>=ceil((r+2)/2).
            a=rng.randint((r+3)//2,r);t=rng.randint((r+3)//2,r+1)
            if it%3==0:t=r+1
            g,h=formal(r,n,a),formal(r,n,t)
            # Necessary counting constraints debar big formal weights in
            # dense designs. Allow one special block, or arbitrary mixtures.
            c,d=(C(n-a,n-r-1),C(n,n-r-1)) if it%3==0 else (rng.randint(0,100),100)
            v=[x*c*C(n-t,n-r-1)+y*(d-c)*C(n-a,n-r-1) for x,y in zip(g,h)]
            sep=check(v);cnt+=1
            if sep<0:
                bad+=1
                if len(examples)<8:examples.append((sep,r,n,a,t,c,d))
            elif sep<best[0]:best=(sep,r,n,a,t)
print(cnt,"formal copaving mixtures:",bad,"alarms",examples,"best",best)
```

