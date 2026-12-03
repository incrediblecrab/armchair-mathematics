```python
import itertools, math, time
from collections import defaultdict
import numpy as np
from scipy import sparse
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

V=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])
D=np.array([(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),(1,1,0),(1,-1,0)])
# Enumerate shift types using exact rational interior samples; group by translates and tetrahedral symmetries.
H=set(tuple((V@np.array(s))//29) for s in itertools.product(range(1,29),repeat=3) if np.all((V@np.array(s))%29))
def canon(h):
    orbit=set()
    for p in itertools.permutations(range(4)):
        t=np.array(h)[list(p)]
        # V.T @ V = 4 I; canonical form modulo V Z^3
        orbit.add((sum(h),tuple((V.T@t)%4)))
    return min(orbit)
cls=defaultdict(list)
for h in sorted(H):cls[canon(h)].append(h)
print("21 shift cells grouped exactly modulo isometric lattice translations:",[(i,v[0],len(v)) for i,v in cls.items()],flush=True)
def inst(n,h):
    k=np.array(list(itertools.product(range(-n,n),repeat=3)))
    k=k[np.all(k@V.T+n+np.array(h)>=0,axis=1)]
    parts=[];g=[]
    for i,d in enumerate(D):
        u,j=np.unique(np.cross(k,d),axis=0,return_inverse=True)
        parts.append(sparse.csc_matrix((np.ones(len(k)),(np.arange(len(k)),j)),shape=(len(k),len(u))))
        g.extend([i]*len(u))
    return k,sparse.hstack(parts,format="csc"),np.array(g)
for n in [3,4,5,6,8]:
    for v in cls.values():
        h=v[0]
        k,A,g=inst(n,h)
        C=(g<3).astype(float); E=1-C
        costs=np.array([len({(i,tuple(np.cross(p,D[i]))) for p in k for i in [3+2*j+int(p[j]<0)]}) for j in range(3)])
        T=min(costs)
        w=E+np.sqrt(2)*C
        lp=linprog(w,A_ub=-A,b_ub=-np.ones(len(k)),method="highs")
        if lp.fun>T-1e-6:
            print(n,h,len(k),"LP tight",T,flush=True)
            continue
        # Rational slope interval of supporting constraints bounding any improving (a,b) count.
        slopes=[1.0,1.25,4/3,1.375,1.4,1.41,1.4142,1.42,1.425,1.45,1.5,1.6,2.,3.]
        cuts=[(s,linprog(E+s*C,A_ub=-A,b_ub=-np.ones(len(k)),method="highs").fun) for s in slopes]
        poss=[(a,b) for b in range(1,math.ceil(T/math.sqrt(2))) for a in [math.ceil(T-b*math.sqrt(2))-1] if all(a+s*b>=l-1e-7 for s,l in cuts)]
        print(n,h,len(k),"T",T,"LP",round(lp.fun,7),"possible cheaper (edge,coord)",poss,flush=True)
        for a,b in poss[:6] if n<=5 else []:
            mat=sparse.vstack([A,sparse.csr_matrix(np.vstack([E,C]))],format='csc')
            rr=milp(w*0,integrality=np.ones(len(g)),bounds=Bounds(0,1),
                constraints=LinearConstraint(mat,np.r_[np.ones(len(k)),-np.inf,b],np.r_[np.full(len(k),np.inf),a,b]),
                options={'time_limit':6})
            print("  ",(a,b),rr.message,flush=True)
```

