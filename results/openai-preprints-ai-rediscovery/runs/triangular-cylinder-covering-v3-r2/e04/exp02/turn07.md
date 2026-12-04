```python
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
from fractions import Fraction as F
from itertools import product,combinations
from functools import reduce
from math import gcd,isqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Cover intervals of shared metrics, rather than optimizing a separate metric per axis.
start=monotonic()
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
S=np.array(sorted(fac)); N,h=S[:,:3],S[:,3]
D=[v for v in product((-1,0,1),repeat=3) if any(v) and next(i for i in v if i)==1]
N2=np.array([(0,1152,1152),(0,384,-528),(1152,0,-1152),(72,-384,312),
             (72,384,-312),(384,0,528),(384,-72,312),(384,72,312)])
def br(v): return F(int(np.abs(N2@v).sum()),2304)
def form(v):
    x,y,z=map(int,v)
    return (x*x,y*y,z*z,2*x*y,2*x*z,2*y*z)
def neg(row): return tuple(-x for x in row)
ray=set(D)
for a,b in combinations(N,2):
    v=np.cross(a,b)
    if v.any():
        w=prim(v); ray.add(w if next(x for x in w if x)>0 else neg(w))
ineq=[(form(d),br(d)**2) for d in sorted(ray)] + [(neg(form(d)),0) for d in sorted(ray)]
I=[tuple(int(i==j) for j in range(6)) for i in range(6)]
# x,y can be interchanged via the affine symmetry (y,x,1-t) of H.
ineq.append(((1,-1,0,0,0,0),0))
den=10**8

def caps(radius,lo,hi):
    R=ineq+[(I[2],hi),(neg(I[2]),-lo)]
    R+= [(s,radius) for i in range(3,6) for s in (I[i],neg(I[i]))]
    A=np.array([r for r,t in R],float); b=np.array([t for r,t in R],float)
    C=[]
    for d in D:
        q=form(d)
        lp=linprog(-np.array(q,float),A_ub=A,b_ub=b,bounds=(None,None),method="highs")
        assert lp.success,lp.message
        # Exact weak-duality upper bound, using |G_ij|<=4 by PSD and coordinate brightness.
        Y=np.maximum(0,np.rint(-lp.ineqlin.marginals*den)).astype(np.int64)
        res=[x*den for x in q]; val=F(0)
        for j in np.flatnonzero(Y):
            y=int(Y[j]); r,t=R[j]
            val+=y*t
            for i in range(6): res[i]-=y*r[i]
        upper=min(br(d)**2,F(val+4*sum(map(abs,res)),den))
        if upper<=0: C.append(4*den); continue
        C.append(min(4*den,isqrt(den**2*upper.denominator//upper.numerator)))
    return np.array(C,np.int64)

cache={}
def prep(n):
    if n in cache: return cache[n]
    sub=24
    J=np.array(list(product(range(-n,n),range(-n,n),range(n))))
    hi=N.clip(min=0).sum(1); lo=N.clip(max=0).sum(1)
    J=J[(24*(J@N.T+lo)<n*h).all(1)]
    f=np.full(len(J),sub**3,dtype=np.int64)
    boundary=np.flatnonzero((24*(J@N.T+hi)>n*h).any(1))
    offsets=24*(np.array(list(product(range(sub),repeat=3)))@N.T+hi)
    slack=sub*(n*h-24*(J[boundary]@N.T))
    for k in range(0,len(boundary),8):
        f[boundary[k:k+8]]=(offsets[None,:,:]<=slack[k:k+8,None,:]).all(2).sum(1)
    J=J[f>0]; f=f[f>0]
    rows=[]; ids=[]
    for i,d in enumerate(D):
        l=next(j for j in range(3) if d[j])
        _,g=np.unique(J-J[:,l:l+1]*d,axis=0,return_inverse=True)
        rows.extend(g+len(ids))
        ids.extend([i]*(1+int(g.max())))
    A=coo_matrix((np.ones(len(rows)),(rows,np.tile(np.arange(len(J)),len(D)))),
                 shape=(len(ids),len(J))).tocsr()
    cache[n]=A,np.array(ids),f,n*n*sub**3*den
    return cache[n]

pool=[]
def recycled(C):
    best=F(0)
    for loads,m in pool:
        factor=min([F(1)]+[F(int(c),int(t)) for c,t in zip(C,loads) if t>c])
        best=max(best,m*factor)
    return best
def pack(n,C):
    if monotonic()-start>271: return F(0)
    A,ids,f,divisor=prep(n)
    r=linprog(-f.astype(float)/24**3,A_ub=A,b_ub=C[ids]/den,bounds=(0,None),
              method="highs-ipm",options={"time_limit":min(22,max(1,280-(monotonic()-start)))})
    if not r.success: return F(0)
    Z=np.floor(den*np.maximum(r.x,0)).astype(np.int64)
    assert sum(map(int,Z))<2**52
    loads=np.zeros(len(D),np.int64)
    np.maximum.at(loads,ids,(A@Z).astype(np.int64))
    # Exact feasible rescaling is handled by recycled.
    mass=F(sum(int(a)*int(b) for a,b in zip(f,Z)),divisor)
    pool.append((loads,mass))
    return recycled(C)

# Each successful leaf proves the result simultaneously for every metric in
# its closed slab and every measurable-base cover in the 13 directions.
def run(rad):
    ok=[]; bad=[]; pending=[(F(0),F(4),0)]
    while pending and monotonic()-start<269:
        a,b,depth=pending.pop()
        C=caps(rad,a,b)
        m=recycled(C)
        if m<F(1,2): m=max(m,pack(8,C))
        if m<F(1,2) and (depth>=2 or m>F(497,1000)):
            m=max(m,pack(10,C))
        if m<F(1,2) and depth>=3 and m>F(488,1000):
            m=max(m,pack(12,C))
        if m>=F(1,2):
            ok.append((a,b,m))
        elif depth<4:
            mid=(a+b)/2
            pending.extend([(mid,b,depth+1),(a,mid,depth+1)])
        else: bad.append((a,b,m))
    print("radius",rad,"certified slabs",
          [(str(a),str(b),str(m)) for a,b,m in ok],
          "failed",[(str(a),str(b),round(float(m),6)) for a,b,m in bad],
          "pending",len(pending),"sec",round(monotonic()-start,1),flush=True)
    return not (bad or pending)

for rad in (F(0),F(1,16),F(1,4),F(1,2),F(1),F(4)):
    if monotonic()-start>265: break
    if not run(rad): break
```
