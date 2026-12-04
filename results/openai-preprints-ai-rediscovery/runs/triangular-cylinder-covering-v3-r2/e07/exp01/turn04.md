```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, floor
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from scipy.linalg import qr
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(p):
    g=reduce(gcd,p,0)
    if not g:return None
    if next(x for x in p if x)<0:g=-g
    return tuple(x//g for x in p)
def hull(ps):
    ps=sorted(set(ps))
    def half(it):
        h=[]
        for c in it:
            while len(h)>1:
                a,b=h[-2:]
                if (b[0]-a[0])*(c[1]-a[1])>(b[1]-a[1])*(c[0]-a[0]): break
                h.pop()
            h.append(c)
        return h
    return half(ps)[:-1]+half(reversed(ps))[:-1]
def area2(h):
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:]+h[:1])))
def split(poly,p):
    val=[p[0]*x+p[1]*y+p[2] for x,y in poly]
    if min(val)>=0:return [],poly
    if max(val)<=0:return poly,[]
    lo=[];hi=[]
    for i,(b,v) in enumerate(zip(poly,val)):
        a=poly[i-1];u=val[i-1]
        if u*v<0:
            s=u/(u-v);t=(a[0]+s*(b[0]-a[0]),a[1]+s*(b[1]-a[1]))
            lo.append(t);hi.append(t)
        if v<=0:lo.append(b)
        if v>=0:hi.append(b)
    return lo,hi

A,B,C,D,E=(0,0,0),(8,0,0),(0,8,0),(0,0,8),(-1,1,1)
V=[A,B,C,D,E]
edges=[(a,b,prim(sub(b,a))) for a,b in combinations(V,2)]
# Radon partition: segment BE meets triangle ACD. The first four axes
# have an exactly half-normalized cover by splitting around the segment.
dirs=list(map(prim,[sub(E,B),sub(A,C),sub(A,D),sub(C,D),
                    sub(B,C),sub(E,C),sub(B,A),sub(E,A),
                    tuple(B[j]+A[j]-C[j]-D[j] for j in range(3)),
                    tuple(2*C[j]-B[j]-E[j] for j in range(3))]))
den=1048573
rng=np.random.default_rng(591)
pts=[]
for T in combinations(V,4):
    a,b,c,d=T
    if not dot(sub(b,a),cross(sub(c,a),sub(d,a))):continue
    for N in [20000,12000]:
        if N==20000:
            w=np.diff(np.pad(np.sort(rng.integers(1,den,(N,3)),axis=1),((0,0),(1,1)),
                             constant_values=(0,den)),axis=1)
        else:
            # Thin boundary regions matter for the binary oracle.
            g=rng.gamma(.45,1,(N,4));w=(g/g.sum(axis=1)[:,None]*den).astype(np.int64)
            w[:,3]=den-w[:,:3].sum(axis=1)
        pts.append(w@np.asarray(T,dtype=np.int64))
pts=np.vstack(pts)
costs=[];col=[];sizes=[];valid=np.ones(len(pts),dtype=bool)
for d in dirs:
    k=max(range(3),key=lambda j:abs(d[j]));i,j=[u for u in range(3) if u!=k]
    H=hull((F(v[i]*d[k]-v[k]*d[i],d[k]),F(v[j]*d[k]-v[k]*d[j],d[k])) for v in V)
    whole=area2(H);pp=set()
    for a,b,e in edges:
        n=cross(e,d)
        if not any(n):continue
        for v in V:
            for t in [-1,0,1]:
                off=tuple(2*(x+y)+t*z for x,y,z in zip(a,v,E))
                p=prim(tuple(4*z for z in n)+(-dot(n,off),))
                ss=[dot(p[:3],u)+p[3] for u in V]
                if min(ss)<0<max(ss):pp.add(p)
    pp=sorted(pp);cells={0:H}
    for l,p in enumerate(pp):
        new={}
        for key,h in cells.items():
            lo,hi=split(h,(p[i],p[j],p[3]))
            if lo:new[key]=lo
            if hi:new[key|1<<l]=hi
        cells=new
    f=[];lookup={}
    for key,h in cells.items():
        lookup[key]=len(f);f.append(area2(h)/whole)
    assert min(f)>0 and sum(f)==1
    costs.append(f)
    pp=np.asarray(pp,dtype=np.int64)
    obs=np.empty(len(pts),dtype=np.int32)
    for l in range(0,len(pts),10000):
        P=pts[l:l+10000]
        val=P@pp[:,:3].T+den*pp[:,3]
        ok=np.all(val!=0,axis=1);valid[l:l+len(P)] &= ok
        packs=np.packbits(val>0,axis=1,bitorder="little")
        obs[l:l+len(P)]=[lookup.get(int.from_bytes(row.tobytes(),"little"),-1) for row in packs]
    col.append(obs)
    print("axis",d,"cuts/cells",len(pp),len(f),flush=True)

def exactdual(M,cf,y):
    # Recover a rational basic dual from tight cell inequalities.  Never
    # accept it without checking every original capacity exactly.
    S=np.flatnonzero(y>1e-10)
    tight=np.flatnonzero(np.abs(M.T@y-np.array(cf,float))<2e-10)
    if len(S)>320 or len(tight)<len(S):return None
    mat=M[S][:,tight].toarray()
    _,R,piv=qr(mat,mode="economic",pivoting=True)
    if min(np.abs(np.diag(R)))<1e-8:return None
    js=tight[piv[:len(S)]]
    mat=DomainMatrix.from_Matrix(Matrix(M[S][:,js].toarray().astype(int).T.tolist()))
    rhs=DomainMatrix.from_Matrix(Matrix([cf[j] for j in js]))
    mat,rhs=mat.unify(rhs)
    num,dem=mat.solve_den(rhs)
    w=[F(v)/F(num.domain.to_sympy(dem)) for v in num.to_Matrix()]
    if min(w)<0:return None
    use=[F(0)]*M.shape[1]
    for s,v in zip(S,w):
        for j in M.indices[M.indptr[s]:M.indptr[s+1]]:use[j]+=v
    return sum(w) if all(u<=f for u,f in zip(use,cf)) else None

for extra in [[4],[5],[6],[7],[8],[9],[4,5],[8,9]]:
    axes=[0,1,2,3]+extra
    cf=sum((costs[i] for i in axes),[]);obj=np.array(cf,float)
    starts=np.cumsum([0]+[len(costs[i]) for i in axes])
    rows=np.unique(np.array([col[i][valid]+s for i,s in zip(axes,starts)]).T,axis=0)
    assert np.all(rows>=0)
    rng.shuffle(rows,axis=0)
    nr,nd=rows.shape
    M=csr_matrix((np.ones(rows.size),rows.ravel(),np.arange(0,rows.size+1,nd)),shape=(nr,len(cf)))
    active=np.arange(min(nr,1000));lb=F(0)
    for it in range(28):
        T=M[active]
        lp=linprog(obj,A_ub=-T,b_ub=-np.ones(len(active)),bounds=(0,None),method="highs")
        assert lp.success
        y=-lp.ineqlin.marginals
        v=1-M@lp.x
        bad=np.flatnonzero(v>1e-8)
        if lp.fun>=.5-1e-9 or not len(bad):break
        active=np.union1d(active,bad[np.argsort(-v[bad],kind="stable")[:400]])
    q=10**11;yy=np.maximum(0,np.floor(y*q)).astype(np.int64)
    u=T.astype(np.int64).T@yy
    lb=F(int(yy.sum()))/max([F(q)]+[F(int(t))/c for t,c in zip(u,cf) if t])
    if abs(lp.fun-.5)<1e-9:
        ex=exactdual(T,cf,y)
        if ex is not None:lb=max(lb,ex)
    print("extra",extra,"rows",nr,"LP",round(lp.fun,10),"exact dual",lb,flush=True)
    if lp.fun<.5-1e-8:
        fit=milp(obj,integrality=np.ones(len(obj)),bounds=Bounds(0,1),
                 constraints=LinearConstraint(M,1,np.inf),options={"time_limit":16,"mip_rel_gap":0})
        if fit.x is not None:
            sel=np.flatnonzero(fit.x>.5)
            assert np.all(np.asarray(M[:,sel].sum(axis=1)).ravel()>=1)
            print("sampled binary",sum(cf[j] for j in sel),"by axis",
                  [sum(cf[j] for j in sel if l<=j<h) for l,h in zip(starts,starts[1:])],
                  "MIP bound",fit.mip_dual_bound,flush=True)
```
