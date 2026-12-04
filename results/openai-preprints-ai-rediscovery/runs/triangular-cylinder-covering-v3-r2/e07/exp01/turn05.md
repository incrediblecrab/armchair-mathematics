```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd,lcm,isqrt,floor
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d):
    g=reduce(gcd,d,0)
    if not g:return None
    if next(x for x in d if x)<0:g=-g
    return tuple(x//g for x in d)
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def hull(S):
    S=sorted(set(S))
    def half(it):
        out=[]
        for p in it:
            while len(out)>1 and det(sub(out[-1],out[-2]),sub(p,out[-2]))<=0:out.pop()
            out.append(p)
        return out
    return half(S)[:-1]+half(reversed(S))[:-1]
def len2(d):return dot(d,d)+sum(d)**2
def lower_sqrt(r):
    q=10**9
    return F(isqrt(r.numerator*q*q//r.denominator),q)

def run(L,p,q,s,n):
    # Radon coordinates: the plane z=0 meets the two-pole segment at O.
    # This includes asymmetric splits with two distinct small barycentric coordinates.
    O=(p,q,0)
    V=[(0,0,0),(L,0,0),(0,L,0),(p,q,L-s),(p,q,-s)]
    A,B,C,H,J=V
    dirs=[]
    def add(d):
        d=prim(d)
        if d and d not in dirs:dirs.append(d)
    for u,v in [(H,J),(A,B),(A,C),(B,C)]:add(sub(u,v))
    for u in [H,J]:
        for v in [A,B,C]:add(sub(u,v))
    nedge=len(dirs)
    for i,j in combinations(range(5),2):
        for k,m in combinations([u for u in range(5) if u not in (i,j)],2):
            add(tuple(V[i][r]+V[j][r]-V[k][r]-V[m][r] for r in range(3)))
    fac=[]
    for a,b,c in combinations(V,3):
        h=cross(sub(b,a),sub(c,a))
        if not any(h):continue
        ss=[dot(h,sub(v,a)) for v in V]
        if min(ss)>=0 or max(ss)<=0:fac.append(h)
    assert len(fac)==6
    def br(d):return F(sum(abs(dot(h,d)) for h in fac),2)
    rays={prim(cross(h,g)) for h,g in combinations(fac,2)}-{None}
    m2=min(br(d)**2/len2(d) for d in rays)

    rng=np.random.default_rng(945)
    den=65521;ps=[]
    for tri in combinations(V[:3],2):
        T=np.asarray([*tri,H,J],dtype=np.int64)
        for exponent in [1,.38]:
            w=rng.gamma(exponent,1,(20000,4))
            w=np.floor(den*w/w.sum(axis=1)[:,None]).astype(np.int64)
            w[:,3]=den-w[:,:3].sum(axis=1)
            ps.append(w@T)
    P=np.vstack(ps)
    cf=[];cp=[];cols=[];ends=[0];valid=np.ones(len(P),dtype=bool)
    for d in dirs:
        k=max(range(3),key=lambda j:abs(d[j]));a,b=[i for i in range(3) if i!=k]
        def chart(v):return (d[k]*v[a]-d[a]*v[k],d[k]*v[b]-d[b]*v[k])
        oo=chart(O);poly=[sub(t,oo) for t in hull(chart(v) for v in V)]
        ar=[det(x,y) for x,y in zip(poly,poly[1:]+poly[:1])]
        assert min(ar)>0 and F(sum(ar),abs(d[k]))==br(d)
        X=d[k]*P[:,a]-d[a]*P[:,k]-den*oo[0]
        Y=d[k]*P[:,b]-d[b]*P[:,k]-den*oo[1]
        ids=np.full(len(P),-1,dtype=np.int32)
        ratio=lower_sqrt(br(d)**2/len2(d)/m2)
        assert ratio>=1
        for x,y,S in zip(poly,poly[1:]+poly[:1],ar):
            U=n*(X*y[1]-Y*y[0]);W=n*(x[0]*Y-x[1]*X);D=S*den
            inside=(U>0)&(W>0)&(U+W<n*D)
            ok=inside&(U%D!=0)&(W%D!=0)&((U+W)%D!=0)
            i=U[ok]//D;j=W[ok]//D
            local=i*(2*n-i)+2*j+((U[ok]%D+W[ok]%D)>D)
            assert np.all((0<=local)&(local<n*n)) and np.all(ids[ok]<0)
            ids[ok]=len(cf)+local
            f=F(S,sum(ar)*n*n)
            cf.extend([f]*(n*n));cp.extend([f*ratio]*(n*n))
        valid &= ids>=0;cols.append(ids);ends.append(len(cf))
    print("Radon L,p,q,s",L,p,q,s,"mesh",n,"regular brightness²",m2,
          "rays",len(rays),"interior samples",valid.sum(),flush=True)
    for nd in [nedge,len(dirs)]:
        R=np.unique(np.array(cols[:nd])[:,valid].T,axis=0)
        rng.shuffle(R,axis=0)
        nc=ends[nd];nr=len(R)
        M=csr_matrix((np.ones(R.size),R.ravel(),np.arange(0,R.size+1,nd)),shape=(nr,nc))
        lattice=lcm(*(x.denominator for x in cf[:nc]))
        for nm,cost in [("normalized",cf[:nc]),("regular",cp[:nc])]:
            obj=np.array(cost,float);active=np.arange(min(nr,1000));lb=F(0)
            for it in range(24):
                T=M[active]
                lp=linprog(obj,A_ub=-T,b_ub=-np.ones(len(active)),bounds=(0,None),method="highs")
                assert lp.success
                qd=10**11;yy=np.maximum(0,np.floor(-lp.ineqlin.marginals*qd)).astype(np.int64)
                used=T.astype(np.int64).T@yy
                sc=max([F(qd)]+[F(int(u))/f for u,f in zip(used,cost) if u])
                lb=F(int(yy.sum()))/sc
                ilb=F(-(-lb*lattice//1),lattice) if nm=="normalized" else lb
                bad=np.flatnonzero(M@lp.x<1-1e-8)
                if ilb>=F(1,2) or not len(bad):break
                rng.shuffle(bad);active=np.union1d(active,bad[:600])
            print(nd,"axes",nc,"cells",nr,"observed chambers",nm,
                  "dual",str(lb),"binary LB",str(ilb),"lattice",lattice,flush=True)
            if ilb>=F(1,2):
                if nm=="normalized":break
                continue
            if lp.fun>.4999999:continue
            fit=milp(obj,integrality=np.ones(nc),bounds=Bounds(0,1),
                     constraints=LinearConstraint(M,1,np.inf),
                     options={"time_limit":12,"mip_rel_gap":0})
            if fit.x is not None:
                sel=np.flatnonzero(fit.x>.5)
                assert np.all(np.asarray(M[:,sel].sum(axis=1)).ravel()>=1)
                print("sampled binary normalized",sum(cf[j] for j in sel),"by axis",
                      [(d,sum(cf[j] for j in sel if l<=j<h)) for d,l,h in
                       zip(dirs,ends,ends[1:]) if np.any((l<=sel)&(sel<h))],flush=True)

for pars in [(9,1,1,1,4),(12,1,3,2,4),(8,1,2,3,4),(12,2,5,1,4)]:
    run(*pars)
```
