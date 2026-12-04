```python
from itertools import product, combinations_with_replacement
from math import comb, isqrt, prod
import numpy as np
from scipy.optimize import linprog

def K(n,k,h):
    return sum((-1)**j*comb(h,j)*comb(n-h,k-j)
               for j in range(k+1) if j<=h and k-j<=n-h)

def run(N,D,fold,positive=False):
    W=(1,2,3)
    cells=list(product(*(range(n+1) for n in N)))
    S=[s for s in cells if sum(s)%2 and sum(k*w*w for k,w in zip(s,W))<=D]
    if not S: return 0
    M=np.array([[prod(K(n,k,t) for n,k,t in zip(N,s,h)) for s in S] for h in cells])
    rows=[*M,*-M]
    rhs=[1]*len(rows)
    def coeff(*ii):
        key=tuple(ii.count(j) for j in range(3))
        return np.array([int(s==key) for s in S])
    b=[coeff(j) for j in range(3)]
    obj=sum(n*w*bb for n,w,bb in zip(N,W,b))
    for j in range(3):
        rows.append(-b[j])
        di=max((sum(s) for s in cells if s[j] and sum(k*w*w for k,w in zip(s,W))<=D),default=0)
        rhs.append(-2.**(1-di) if positive else 0)
    if fold:
        for i,j in combinations_with_replacement(range(3),2):
            R=[N[k]-(i==k)-(j==k) for k in range(3)]
            if min(R)<0: continue
            for sig in (-1,1):
                terms=[min(W[i],W[j])*(b[i]+sig*b[j])]
                terms += [r*W[k]*(b[k]+sig*coeff(i,j,k)) for k,r in enumerate(R) if r]
                # Folded singleton coefficients have denominator dividing 64.
                cap=isqrt(64**2*D)/64
                for signs in product((-1,1), repeat=len(terms)):
                    rows.append(sum(a*t for a,t in zip(signs,terms)))
                    rhs.append(cap)
    lp=linprog(-obj,A_ub=np.array(rows),b_ub=rhs,bounds=(None,None),method="highs")
    if lp.status==2: return -1
    assert lp.success,lp.message
    return -lp.fun

def scan(N):
    total=sum(n*w*w for n,w in zip(N,(1,2,3)))
    stages=[[],[],[]]
    for D in range(1,total+1):
        # A strict Boolean win requires objective at least this exact dyadic.
        threshold=(isqrt(128**2*D)+1)/128
        if run(N,D,False)<threshold-1e-8: continue
        stages[0].append(D)
        if run(N,D,True)<threshold-1e-8: continue
        stages[1].append(D)
        if run(N,D,True,True)>=threshold-1e-8: stages[2].append(D)
    return stages

first=(3,3,2)
for N in [first]+[(a,b,8-a-b) for a in range(1,7) for b in range(1,8-a)
                   if (a,b,8-a-b)!=first]:
    print(N, *scan(N), flush=True)
```
