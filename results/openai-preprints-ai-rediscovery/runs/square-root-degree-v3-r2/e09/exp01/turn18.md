```python
from itertools import product
from math import comb, prod, gcd, lcm
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Extract compact integer infeasibility certificates from the corner splits
# that were necessary in the independent box verifier. Group no coordinates
# beyond the stated three classes.
def K(n,r,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,r-i)
               for i in range(max(0,r+h-n),min(h,r)+1))

def corner_cert(k,mask,v):
    R=list(product(*(range(a+1) for a in k)))
    M=[prod(comb(a,i) for a,i in zip(k,h)) for h in R]
    S=[r for i,r in enumerate(R) if mask>>i&1]
    units=[tuple(int(i==j) for i in range(3)) for j in range(3)]
    rows=units+[r for i,r in enumerate(R) if not mask>>i&1]
    G=[2**(sum(k)-max(sum(r) for r in S if r[j])) for j in range(3)]
    y=[g*i for g,i in zip(G,v)]+[0]*(len(rows)-3)
    T=np.array([[prod(K(a,j,i) for a,j,i in zip(k,r,h)) for h in R] for r in rows])
    # Normalize each separating cut to gap >=1, then minimize the l1 norm
    # of its row multipliers, to find small human-readable certificates.
    A=T[:,1:-1]
    s,n=A.shape
    print("partition",k,"mask",hex(mask),"G",G,"target",y[:3],"maximal signatures",
          [r for r in S if not any(r!=t and all(i<=j for i,j in zip(r,t)) for t in S)])
    def extract(fixed):
        yy=np.array(y)-fixed[0]*T[:,0]-fixed[1]*T[:,-1]
        M0=np.array(M[1:-1])
        eq=np.r_[-yy,yy,M0]
        res=linprog(np.r_[np.ones(2*s),np.zeros(n)],
                    A_ub=np.vstack((np.c_[A.T,-A.T,-np.eye(n)],eq)),
                    b_ub=np.r_[np.zeros(n),-1],bounds=(0,None),method="highs")
        if not res.success: return None
        z=[F(float(x)).limit_denominator(10000) for x in res.x[:s]-res.x[s:2*s]]
        D=lcm(*(q.denominator for q in z)); z=[int(D*q) for q in z]
        g=gcd(*z); z=[x//g for x in z]
        w=[sum(q*int(x) for q,x in zip(z,col)) for col in T.T]
        target=sum(a*b for a,b in zip(z,y))
        U=w[0]*fixed[0]+w[-1]*fixed[1]+sum(m*max(0,a) for m,a in zip(M[1:-1],w[1:-1]))
        assert target>U
        return [(r,zj) for r,zj in zip(rows,z) if zj],target,U
    for fixed in product(range(2),repeat=2):
        print(fixed,extract(fixed))

for k,mask,v in [((5,1,1),0x17ff,(5,1,1)),((4,2,1),0x477df,(4,2,1)),
                 ((3,2,2),0x2cbeff,(3,2,2))]:
    corner_cert(k,mask,v)
```

