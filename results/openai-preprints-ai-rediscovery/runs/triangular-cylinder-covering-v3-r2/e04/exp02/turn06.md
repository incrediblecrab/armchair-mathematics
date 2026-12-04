```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from itertools import product, combinations
from fractions import Fraction as F
from functools import reduce
from math import gcd,isqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

V=np.array([(-24,0,0),(24,0,0),(0,-24,24),(0,24,24),(11,0,16),(0,11,8)],int)
def prim(a): return tuple(int(i)//reduce(gcd,map(int,a)) for i in a)
fac=set()
for a,b,c in combinations(V,3):
    u=np.cross(b-a,c-a)
    if not u.any(): continue
    z=(V-a)@u
    if z.min()<0<z.max(): continue
    if z.min()>=0: u=-u
    u=np.array(prim(u)); fac.add((*u,int(a@u)))
N,h=np.array(sorted(fac))[:,:3],np.array(sorted(fac))[:,3]
D=np.array([v for v in product((-1,0,1),repeat=3) if any(v) and next(i for i in v if i)==1])
N2=np.array([(0,1152,1152),(0,384,-528),(1152,0,-1152),(72,-384,312),
             (72,384,-312),(384,0,528),(384,-72,312),(384,72,312)])
def br(v): return F(int(np.abs(N2@v).sum()),4*24**2)
rays=np.array(sorted({prim(np.cross(a,b)) for a,b in combinations(N,2) if np.cross(a,b).any()}))
def caps(G):
    def sq(v): return int(v@G@v)
    m=max(F(sq(v))/br(v)**2 for v in rays)
    def sqrtlo(t): return F(isqrt(t.numerator*10**16//t.denominator),10**8)
    return [sqrtlo(m/sq(v)) for v in D]
ind=[1/br(v) for v in D]
metrics=[("ind",ind)]+[(str(k),caps(np.diag([100,100,k]))) for k in (1,100,175,300)]

# For each fractional part u={n x}, use independent lattice-row packings
# z_j(u) constant on small subcubes of u-space. Define rho(x)=n*z_floor(nx)({nx}).
# On a d-line, time steps 1/n leave u invariant, so the same packing bounds
# the whole row. Fubini then permits averaging the certified masses.
def prep(n,k):
    J=np.array(list(product(range(-n,n),range(-n,n),range(n))))
    slack=k*(n*h-24*(J@N.T))
    hi=N.clip(min=0).sum(1)
    groups={}
    for o in product(range(k),repeat=3):
        m=(24*(o@N.T+hi)<=slack).all(1)
        key=m.tobytes()
        groups[key]=groups.get(key,0)+1
    data=[]
    for key,count in groups.items():
        P=J[np.frombuffer(key,dtype=bool)]
        R=[]; capid=[]
        for i,d in enumerate(D):
            l=np.flatnonzero(d)[0]
            _,g=np.unique(P-P[:,l:l+1]*d,axis=0,return_inverse=True)
            R.extend(g+len(capid))
            capid.extend([i]*(1+int(g.max())))
        A=coo_matrix((np.ones(len(R)),(R,np.tile(np.arange(len(P)),len(D)))),
                     shape=(len(capid),len(P))).tocsr()
        data.append((A,np.array(capid),count))
    return data

start=monotonic()
def pack(data,n,k,weights):
    den=10**8
    # Round down the capacities once, then use an integer post-repair on each packing.
    cap=np.array([int(t*den) for t in weights],np.int64)
    total=0
    for A,I,count in data:
        if monotonic()-start>266: return None
        r=linprog(-np.ones(A.shape[1]),A_ub=A,b_ub=cap[I]/den,bounds=(0,None),method="highs",
                  options={"time_limit":5.})
        if not r.success: return None
        Z=np.floor(np.maximum(r.x,0)*den).astype(np.int64)
        # Exact integer sums (all sums are well below 2^53).
        assert Z.sum()<2**52
        excess=max(0,int(np.max(A@Z-cap[I])))
        Z=np.maximum(0,Z-excess)
        assert np.all(A@Z<=cap[I])
        total+=count*int(Z.sum())
    return F(total,n*n*k**3*den)

for n,k,ms in [(4,4,metrics),(6,3,metrics),(8,2,metrics),(5,7,metrics[:1]),
               (7,5,metrics[:1]),(9,3,metrics[:1]),(10,4,metrics[:1])]:
    if monotonic()-start>262: break
    data=prep(n,k)
    print("lattice/subdivision/patterns",n,k,len(data),flush=True)
    for name,w in ms:
        q=pack(data,n,k,w)
        if q is None:
            print("stopped by budget",flush=True); break
        print("metric",name,"certified arbitrary-base bound",q,float(q),"time",round(monotonic()-start,1),flush=True)
```
