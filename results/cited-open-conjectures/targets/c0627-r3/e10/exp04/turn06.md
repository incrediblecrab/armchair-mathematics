```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog

# Rank 7: translate the singleton to zero. The 17 doubled columns have
# ternary kernel C of size at least 3^10. Marking each column by 1 and
# using D(C_3^8)=17 forces a Boolean word v in C of weight divisible by 3.
# A cap excludes weight 3, so condition separately on t=6,9,12,15.
@lru_cache(None)
def chars(n):
    types = [(a,b) for a in range(n+1) for b in range(n-a+1)]
    K = np.zeros((len(types),len(types),2),dtype=np.int64)
    for j,(i,k) in enumerate(types):
        poly = {(0,0):(1,0)}
        for e in [0]*(n-i-k)+[1]*i+[2]*k:
            q = defaultdict(lambda:[0,0])
            for (a,b),(x,y) in poly.items():
                roots = ((x,y),(-y,x-y),(y-x,-x))
                for key,(z,w) in (((a,b),roots[0]),((a+1,b),roots[e]),
                                    ((a,b+1),roots[-e])):
                    q[key][0] += z
                    q[key][1] += w
            poly=q
        K[:,j,:] = [poly[h] for h in types]
    return types,K

def conditional(t):
    A,K = chars(t)
    B,J = chars(17-t)
    idxA = {p:i for i,p in enumerate(A)}
    idxB = {p:i for i,p in enumerate(B)}
    def orbit(i,j,k,l):
        # Add 0,v,2v to the primal word; negate both blocks simultaneously.
        z=t-i-j
        return {(a,b,c,d) for a,b in ((i,j),(z,i),(j,z))
                for a,b,c,d in ((a,b,k,l),(b,a,l,k))}
    def legal(i,j,k,l):
        p,q=i+k,j+l
        s=p+2*q
        return s not in (20,21) and (p+q==0 or p+q+int(s%3!=0)>=4)
    reps=[]
    for (i,j),(k,l) in product(A,B):
        o=orbit(i,j,k,l)
        if (i,j,k,l)==min(o) and all(legal(*v) for v in o):
            reps.append((i,j,k,l))
    assert reps[0]==(0,0,0,0)
    # Average character sums over dual compositions. For frequencies
    # orthogonal to v the real part is constant on each primal type orbit.
    dual=[(i,j,k,l) for (i,j),(k,l) in product(A,B)
          if (i+2*j)%3==0 and (i,j,k,l)!=(0,0,0,0)
          and (i,j,k,l)<=(j,i,l,k)]
    f=np.array([idxA[p[:2]] for p in dual])
    g=np.array([idxB[p[2:]] for p in dual])
    h=np.array([idxA[p[:2]] for p in reps])
    e=np.array([idxB[p[2:]] for p in reps])
    x,y=K[f[:,None],h].transpose(2,0,1)
    z,w=J[g[:,None],e].transpose(2,0,1)
    H=2*x*z-x*w-y*z-y*w
    D=H[:,0]
    assert all(int(v)==2*comb(t,i)*comb(t-i,j)*comb(17-t,k)*comb(17-t-k,l)
               for v,(i,j,k,l) in zip(D,dual))
    # Divide all orbit masses by 3: the orbit {0,v,-v} now has mass 1.
    res=linprog(-np.ones(len(reps)-1),A_ub=-H[:,1:]/D[:,None],
                b_ub=np.ones(len(D)),bounds=(0,None),method="highs",
                options={"primal_feasibility_tolerance":1e-9,
                         "dual_feasibility_tolerance":1e-9})
    if not res.success:
        print("t",t,res.message,flush=True)
        return
    b=[max(0,round(float(a)*10**18/int(d))) for a,d in zip(-res.ineqlin.marginals,D)]
    vals=[sum(p*int(q) for p,q in zip(b,col) if p) for col in H.T]
    worst=max(vals[1:])
    assert worst<0
    upper=3*(vals[0]-worst)//(-worst)
    print("t",t,"allowed primal orbits",len(reps),"dual inequalities",len(D),
          "integer separating polynomial at zero",vals[0],
          "max off zero orbit",worst,"certified size upper",upper,
          "required",3**10,"dual terms",sum(bool(i) for i in b),flush=True)
    if upper>=3**10:
        target=3**9
        xr=[max(0,round(float(z)*10**10)) for z in res.x]
        den=sum(xr)
        mass=[den]+[(target-1)*p for p in xr]
        slack=min(sum(p*int(q) for p,q in zip(mass,row) if p) for row in H)
        print("t",t,"exact size-59049 relaxation feasible",slack>=0,
              "min slack numerator",slack,flush=True)

for t in (6,9,12,15):
    conditional(t)
```
