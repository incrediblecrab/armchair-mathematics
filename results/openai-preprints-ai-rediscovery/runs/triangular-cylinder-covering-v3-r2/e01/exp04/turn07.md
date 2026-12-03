```python
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog

# Seek cell weights that remain valid after ARBITRARY refinement. A layer
# K_t is the union of closed barycentric mesh cells on which max(lambda)<=t.
# Put density b + sum_t c_t 1_{K_t}, in units of 1/sqrt(2).
# For a chord, parametrize its barycentric velocity as p-q with disjoint
# probability vectors p,q. Its parameter length a is at most 1. The length
# in K_t is at most h(a)=[min(a,t/max p)+min(a,t/max q)-a]_+.
# h is 1-Lipschitz. Thus sum c_t <= b lets us bound all chords by a=1.
# At a=1 the chord from q to p realizes all those h's simultaneously.
def fraction(t):
    return sum((-1)**k*comb(4,k)*max(0,1-k*t)**3 for k in range(5))
N=180
D2=np.linspace(.5,1,N+1)
P,Q=np.meshgrid(D2,D2)
idx=P>=Q
P,Q=P[idx],Q[idx]
H2=P**2+(1-P)**2+Q**2+(1-Q)**2
# With at most four nonzero coordinates only 1+3 or 2+2 signs occur.
# For max q between 1/3 and 1/2, vertex q=(Q,Q,1-2Q) maximizes its norm.
small=np.linspace(1/3,.5,N+1)
P=np.r_[P,np.ones_like(small)]
Q=np.r_[Q,small]
H2=np.r_[H2,1+2*small**2+(1-2*small)**2]
for n in [2,4,8,16,32,64]:
    ts=[F(j,n) for j in range(n//4+1,n)]
    A=np.array([np.ones(len(P))]+[
        np.maximum(0,np.minimum(1,float(t)/P)+np.minimum(1,float(t)/Q)-1)
        for t in ts]).T
    vol=np.array([1.]+[float(fraction(t)) for t in ts])
    r=linprog(-vol,A_ub=np.vstack([A,np.r_[-1,np.ones(len(ts))]]),
              b_ub=np.r_[np.sqrt(2/H2),0],bounds=(0,None),method='highs')
    assert r.success
    print("barycentric mesh",n,"candidate mass / target",round(-r.fun*2/3,9))
    print("densities b and (t,c_t)",round(r.x[0],8),
          [(str(t),round(v,8)) for t,v in zip(ts,r.x[1:]) if v>1e-6])
    print("tight sampled constraints (P,Q):",
          [(round(P[i],5),round(Q[i],5)) for i in np.flatnonzero(r.ineqlin.marginals[:-1]<-1e-7)][:20])
```
