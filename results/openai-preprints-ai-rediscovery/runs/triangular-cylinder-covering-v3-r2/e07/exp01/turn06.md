```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, lcm, floor, isqrt
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d):
    m=lcm(*(F(x).denominator for x in d))
    a=tuple(int(x*m) for x in d)
    g=reduce(gcd,a,0)
    if not g:return None
    if next(x for x in a if x)<0:g=-g
    return tuple(x//g for x in a)
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def hull(S):
    S=sorted(set(S))
    def half(it):
        h=[]
        for p in it:
            while len(h)>1 and det(sub(h[-1],h[-2]),sub(p,h[-2]))<=0:h.pop()
            h.append(p)
        return h
    return half(S)[:-1]+half(reversed(S))[:-1]

def run(L,p,q,s,n):
    O=(p,q,0)
    V=[(0,0,0),(L,0,0),(0,L,0),(p,q,L-s),(p,q,-s)]
    A,B,C,H,J=V
    pole=sub(H,J)
    sides=[sub(B,C),sub(C,A),sub(A,B)]
    fac=[]
    for a,b,c in combinations(V,3):
        h=cross(sub(b,a),sub(c,a))
        ss=[dot(h,sub(v,a)) for v in V]
        if min(ss)>=0 or max(ss)<=0:fac.append(h)
    assert len(fac)==6
    def br(d):return sum(abs(dot(h,d)) for h in fac)*F(1,2)
    unit=br(pole)
    assert all(br(e)==unit for e in sides)
    rays={prim(cross(h,g)) for h,g in combinations(fac,2)}-{None}
    def reg2(d):return br(d)**2/(dot(d,d)+sum(d)**2)
    regmin=min(map(reg2,rays))

    # For ANY affine metric, scale its norm so ||v|| <= br(v)/unit.
    # This is exact normalization by the minimum physical brightness.
    # The top face of the brightness ball contains pole +/- t*e.
    # The parallelogram law forces a price increase either on the pole
    # or simultaneously on all three equatorial edge directions.
    t=F(min(p,q,L-p-q),max(s,L-s))
    assert all(br(tuple(x+k*t*y for x,y in zip(pole,e)))==unit
               for e in sides for k in (-1,1))
    tau=1+t*t/3
    assert tau*tau<1+t*t
    dirs=[]
    def add(d):
        d=prim(d)
        if d and d not in dirs:dirs.append(d)
    for d in [pole]+sides:add(d)
    for u,v in combinations(V,2):add(sub(u,v))
    for i,j in combinations(range(5),2):
        for k,m in combinations([u for u in range(5) if u not in (i,j)],2):
            add(tuple(V[i][r]+V[j][r]-V[k][r]-V[m][r] for r in range(3)))
    old=len(dirs)
    for d in sorted(rays):add(d)
    # Include rays on the boundary of the pole's flat brightness face:
    # these can replace a penalized pole at a cheaper physical price.
    for e in sides:
        for k in (-1,1):add(tuple(x+k*t*y for x,y in zip(pole,e)))
    print("Radon", (L,p,q,s), "mesh",n,"old/all axes",old,len(dirs),
          "brightness rays",len(rays),"regular min squared",regmin,
          "affine price dichotomy",tau,flush=True)

    den=65521;rng=np.random.default_rng(20261);pts=[]
    for i,j in combinations(range(3),2):
        for a in [1,.4]:
            g=rng.gamma(a,1,(26000,4))
            w=np.floor(den*g/g.sum(axis=1)[:,None]).astype(np.int64)
            w[:,3]=den-w[:,:3].sum(axis=1)
            pts.append(w@np.asarray([V[i],V[j],H,J],dtype=np.int64))
    P=np.vstack(pts)
    cols=[];fra=[];ends=[0];valid=np.ones(len(P),dtype=bool)
    for d in dirs:
        k=max(range(3),key=lambda j:abs(d[j]));a,b=[i for i in range(3) if i!=k]
        def chart(v):return (d[k]*v[a]-d[a]*v[k],d[k]*v[b]-d[b]*v[k])
        u=chart(O);poly=[sub(x,u) for x in hull(chart(v) for v in V)]
        ar=[det(x,y) for x,y in zip(poly,poly[1:]+poly[:1])]
        assert min(ar)>0 and F(sum(ar),abs(d[k]))==br(d)
        X=d[k]*P[:,a]-d[a]*P[:,k]-den*u[0]
        Y=d[k]*P[:,b]-d[b]*P[:,k]-den*u[1]
        ids=np.full(len(P),-1,dtype=np.int32)
        for x,y,S in zip(poly,poly[1:]+poly[:1],ar):
            U=n*(X*y[1]-Y*y[0]);W=n*(x[0]*Y-x[1]*X);D=S*den
            ok=(U>0)&(W>0)&(U+W<n*D)&(U%D!=0)&(W%D!=0)&((U+W)%D!=0)
            i=U[ok]//D;j=W[ok]//D
            local=i*(2*n-i)+2*j+((U[ok]%D+W[ok]%D)>D)
            assert np.all((0<=local)&(local<n*n)) and np.all(ids[ok]<0)
            ids[ok]=len(fra)+local
            fra.extend([F(S,sum(ar)*n*n)]*(n*n))
        valid &= ids>=0;cols.append(ids);ends.append(len(fra))
    R=np.unique(np.array(cols)[:,valid].T,axis=0);rng.shuffle(R,axis=0)
    nd=len(dirs);nc=len(fra);nr=len(R)
    M=csr_matrix((np.ones(R.size),R.ravel(),np.arange(0,R.size+1,nd)),shape=(nr,nc))
    print("cells / distinct rational witness rows",nc,nr,flush=True)
    active=np.arange(min(nr,1200))
    def lower(cost):
        nonlocal active
        obj=np.array(cost,float)
        for it in range(32):
            T=M[active]
            lp=linprog(obj,A_ub=-T,b_ub=-np.ones(len(active)),bounds=(0,None),method="highs")
            assert lp.success
            Q=10**12
            y=np.maximum(0,np.floor(-lp.ineqlin.marginals*Q)).astype(np.int64)
            use=T.astype(np.int64).T@y
            sc=max([F(Q)]+[F(int(u))/f for u,f in zip(use,cost) if u])
            lb=F(int(y.sum()))/sc
            if lb>F(1,2):break
            gap=1-M@lp.x
            bad=np.flatnonzero(gap>1e-8)
            if not len(bad):break
            # Keep both the worst witnesses and a spread of the others.
            more=bad[np.argsort(-gap[bad],kind="stable")[:320]]
            active=np.union1d(active,np.r_[more,rng.choice(bad,min(len(bad),360),replace=False)])
        return lb,lp.fun
    lbs=[]
    for name,start,end in [("pole",0,ends[1]),("three sides",ends[1],ends[4])]:
        cost=[f*(tau if start<=j<end else 1) for j,f in enumerate(fra)]
        lb,val=lower(cost);lbs.append(lb)
        print(name,"exact lower",lb,"LP",round(val,10),flush=True)
    if min(lbs)>F(1,2):
        print("uniform physical ratio >=",min(lbs),"in EVERY affine image",flush=True)
        return
    lb,val=lower(fra)
    lattice=lcm(*(f.denominator for f in fra))
    print("unpenalized exact binary LB",F(-(-lb*lattice//1),lattice),"LP",round(val,10),flush=True)
    if val<.5-1e-8:
        fit=milp(np.array(fra,float),integrality=np.ones(nc),bounds=Bounds(0,1),
                 constraints=LinearConstraint(M,1,np.inf),
                 options={"time_limit":20,"mip_rel_gap":0})
        if fit.x is not None:
            sel=np.flatnonzero(fit.x>.5)
            assert np.all(np.asarray(M[:,sel].sum(axis=1)).ravel()>=1)
            print("sampled binary",sum(fra[j] for j in sel),"axes",
                  [(d,sum(fra[j] for j in sel if l<=j<h)) for d,l,h in
                   zip(dirs,ends,ends[1:]) if np.any((l<=sel)&(sel<h))],flush=True)

for args in [(12,1,3,2,4),(9,1,1,1,4),(8,1,2,3,4)]:
    run(*args)
```
