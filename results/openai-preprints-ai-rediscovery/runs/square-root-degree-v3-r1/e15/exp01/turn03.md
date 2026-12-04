```python
import math, numpy as np
from fractions import Fraction as F
from scipy.optimize import milp, Bounds, LinearConstraint, linprog

def C(n,k):
    return math.comb(n,k) if 0 <= k <= n else 0

def screen(n,d):
    # Compress truth-table cuts for *any* signed product dictionary: on
    # every Hamming layer count the rows where the corrected seed equals +1.
    # Their generating polynomial is divisible by (1+z)^(n-d) in Z[z]:
    # a j-pin monomial contributes z^j (1+z)^(n-j), and a Boolean truth
    # table has integral coefficients in the negative-bit monomial basis.
    B=np.array([[C(n-d,k-j) for j in range(d+1)] for k in range(n+1)],dtype=np.int64)
    w=np.array([C(n,k) for k in range(n+1)],dtype=np.int64)
    h=np.arange(n+1,-n,-2,dtype=np.int64)
    g=h@B
    step=math.gcd(*map(int,g))
    assert step==1<<(n-d+1)
    g=g//step
    mass=1<<n
    t=((mass+math.isqrt(d*mass**2))//2)//step+1
    # End ordinates are single truth bits. Split to exploit complementary
    # reflection if possible, otherwise solve each small integer problem.
    print("n,d",n,d,"hit units",t,flush=True)
    for a,b in [(0,0),(0,1),(1,0),(1,1)]:
        lo=np.zeros(n+1); hi=w.copy()
        lo[0]=hi[0]=a; lo[n]=hi[n]=b
        R=milp(-g,integrality=np.ones(d+1),bounds=Bounds(-np.inf,np.inf),
               constraints=LinearConstraint(B,lo,hi),
               options={"time_limit":5,"mip_rel_gap":0})
        if R.x is None:
            print((a,b),R.message,flush=True); continue
        x=np.rint(R.x).astype(np.int64)
        y=B@x
        assert np.all(y>=lo) and np.all(y<=hi)
        print((a,b),"gain",F(2*int(g@x)*step,mass)-1,
              "hit?",g@x>=t,"upper units", -R.mip_dual_bound,
              "profile",tuple(map(int,x)) if g@x>=t else "-",flush=True)

for n,d in [(15,7),(17,9),(21,11)]:
    screen(n,d)
```
