```python
from itertools import product
from fractions import Fraction as F
import numpy as np

D = 48
a, b, n, u, v = map(np.array, [(3,-2,1),(1,3,-2),(1,7,11),(5,-3,-2),(3,2,-5)])
Z = np.array([z for z in product(range(-3,4),repeat=3) if z > (0,0,0)])
i,j,k = Z.T
X,Y = np.meshgrid(np.arange(-D//2,D//2+1),np.arange(-D//2,D//2+1),indexing='ij')
S,T = X.ravel(),Y.ravel()
base = D*(i[:,None]*a+j[:,None]*b)
uv = i[:,None]*u+j[:,None]*v
slide = S[:,None]*a+T[:,None]*b
h = D*k[None,:]-S[:,None]*i-T[:,None]*j
best = F(0)
nex = neq = both = 0
for R in range(D,2*D):
    P = np.abs(base[None,:,:]+k[None,:,None]*(R+slide[:,None,:])).sum(2)
    Q = np.abs(R*uv[None,:,:]+h[:,:,None]*n).sum(2)
    p,q = P.min(1),Q.min(1)
    w = p*q
    goal = 57*R*D
    ix = int(np.argmax(w))
    score = F(int(w[ix]),19*R*D)
    if score > best:
        best = score
        record = (F(R,D),F(int(S[ix]),D),F(int(T[ix]),D),F(int(p[ix]),D),F(int(q[ix]),D))
    nex += int((w>goal).sum())
    neq += int((w==goal).sum())
    joint = (p>3*R)&(2*q>19*R)
    both += int(joint.sum())
    if (R-D)%6==0 or R==2*D-1:
        print("r",F(R,D),"max",score,"at",(F(int(S[ix]),D),F(int(T[ix]),D)),
              "ties at 3",int((w==goal).sum()),"both simple bounds fail",int(joint.sum()))
    if np.any(w>goal):
        print("counterexample",record,"product",best,"primal z",Z[P[ix]==p[ix]].tolist(),"dual z",Z[Q[ix]==q[ix]].tolist())
        break
print("best",best,record,"exceedances",nex,"equalities",neq,"both fail",both)
```
