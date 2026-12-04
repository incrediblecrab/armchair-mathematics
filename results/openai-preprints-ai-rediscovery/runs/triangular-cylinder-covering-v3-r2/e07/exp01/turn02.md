```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd,lcm,sqrt,floor
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(p):
    g=reduce(gcd,p,0)
    if not g:return None
    if next(x for x in p if x)<0:g=-g
    return tuple(x//g for x in p)
def plane(a,b,c):
    n=cross(sub(b,a),sub(c,a))
    return prim(n+(-dot(n,a),))
def hull(S):
    pts=sorted(set(S))
    def half(it):
        h=[]
        for c in it:
            while len(h)>1:
                a,b=h[-2:]
                if (b[0]-a[0])*(c[1]-a[1])>(b[1]-a[1])*(c[0]-a[0]):break
                h.pop()
            h.append(c)
        return h
    return half(pts)[:-1]+half(reversed(pts))[:-1]
def area2(h):
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:]+h[:1])))
def splitpoly(poly,p):
    val=[p[0]*x+p[1]*y+p[2] for x,y in poly]
    if min(val)>=0:return [],poly
    if max(val)<=0:return poly,[]
    L=[];R=[]
    for j,(b,v) in enumerate(zip(poly,val)):
        a=poly[j-1];u=val[j-1]
        if u*v<0:
            s=u/(u-v)
            t=(a[0]+s*(b[0]-a[0]),a[1]+s*(b[1]-a[1]))
            L.append(t);R.append(t)
        if v<=0:L.append(b)
        if v>=0:R.append(b)
    return L,R
def vertex(p,q,r):
    a,b,c=p[:3],q[:3],r[:3]
    X,Y,Z=cross(b,c),cross(c,a),cross(a,b)
    h=dot(a,X)
    if not h:return None
    v=tuple(-p[3]*X[i]-q[3]*Y[i]-r[3]*Z[i] for i in range(3))+(h,)
    g=reduce(gcd,v)*(1 if h>0 else -1)
    return tuple(t//g for t in v)

def experiment(N,E,quarters):
    V=[(0,0,0),(N,0,0),(0,N,0),(0,0,N),E]
    W=[v+(1,) for v in V]
    planes={plane(*t) for t in combinations(V,3)}-{None}
    facets=[]; areaVec=[]
    for p in planes:
        ss=[dot(p,w) for w in W]
        if min(ss)<0<max(ss):continue
        n=p[:3];k=max(range(3),key=lambda j:abs(n[j]))
        ar=area2(hull(tuple(v[j] for j in range(3) if j!=k) for v,s in zip(V,ss) if s==0))
        areaVec.append(tuple(F(ar*x,abs(n[k])) for x in n))
        facets.append(p if min(ss)>=0 else tuple(-x for x in p))
    dirs={prim(sub(b,a)) for a,b in combinations(V,2)}
    # Include vertex-to-opposite-edge-midpoint and disjoint-midpoint axes
    # from both tetrahedra, as well as hybrid seams using both split vertices.
    for a,b in combinations(range(5),2):
        others=[i for i in range(5) if i not in (a,b)]
        for c in others:
            dirs.add(prim(tuple(V[a][j]+V[b][j]-2*V[c][j] for j in range(3))))
        for c,d in combinations(others,2):
            dirs.add(prim(tuple(V[a][j]+V[b][j]-V[c][j]-V[d][j] for j in range(3))))
    dirs=sorted(dirs-{None})
    for T in (V[:4],[E,*V[1:4]]):
        bary=[]
        for i in range(4):
            p=plane(*(v for j,v in enumerate(T) if i!=j))
            bary.append(tuple(F(x,dot(p,T[i]+(1,))) for x in p))
        def addp(q):
            g=lcm(*(x.denominator for x in q))
            planes.add(prim(tuple(int(x*g) for x in q)))
        for I in [(i,) for i in range(4)]+[(0,i) for i in (1,2,3)]:
            for a in ((1,2,3) if quarters else (2,)):
                addp([4*sum(bary[i][j] for i in I)-a*(j==3) for j in range(4)])
        for i,j in combinations(range(4),2):
            addp([x-y for x,y in zip(bary[i],bary[j])])
    cut=sorted(p for p in planes if p and min(dot(p,w) for w in W)<0<max(dot(p,w) for w in W)
               and any(dot(p[:3],d)==0 for d in dirs))
    pp=sorted(set(cut)|{prim(p) for p in facets})
    vs=set()
    for ps in combinations(pp,3):
        v=vertex(*ps)
        if v and all(dot(p,v)>=0 for p in facets):vs.add(v)
    sign=np.sign(np.array(cut,dtype=np.int64)@np.array(sorted(vs),dtype=np.int64).T).astype(np.int8)
    chambers=[]
    def visit(j,ids,mask):
        if j==len(cut):
            chambers.append(mask);return
        s=sign[j,ids]
        if np.any(s<0):visit(j+1,ids[s<=0],mask)
        if np.any(s>0):visit(j+1,ids[s>=0],mask|(1<<j))
    visit(0,np.arange(len(vs)),0)
    def bright(d):return sum(abs(dot(A,d)) for A in areaVec)/2
    def len2(d):return dot(d,d)+sum(d)**2
    rays={prim(cross(p[:3],q[:3])) for p,q in combinations(facets,2)}-{None}
    m2=min(bright(d)**2/len2(d) for d in rays)
    costs=[];pc=[];ids_by_dir=[];colDir=[]
    for di,d in enumerate(dirs):
        k=max(range(3),key=lambda j:abs(d[j]))
        ii=[j for j in range(3) if j!=k]
        poly=hull(tuple(F(v[j]*d[k]-v[k]*d[j],d[k]) for j in ii) for v in V)
        ar=area2(poly)
        assert ar*abs(d[k])==bright(d)
        cells={0:poly};mask=0
        for j,p in enumerate(cut):
            if dot(p[:3],d):continue
            bit=1<<j;mask|=bit
            new={}
            for key,poly in cells.items():
                lo,hi=splitpoly(poly,(p[ii[0]],p[ii[1]],p[3]))
                if lo:new[key]=lo
                if hi:new[key|bit]=hi
            cells=new
        weight=sqrt(bright(d)**2/len2(d)/m2)
        lookup={};tot=F(0)
        for key,poly in cells.items():
            f=area2(poly)/ar
            assert f>0
            lookup[key]=len(costs);costs.append(f);pc.append(float(f)*weight);colDir.append(di)
            tot+=f
        assert tot==1
        ids_by_dir.append([lookup[c&mask] for c in chambers])
    idx=np.array(ids_by_dir).T.ravel()
    M=csr_matrix((np.ones(len(idx)),idx,np.arange(0,len(idx)+1,len(dirs))),
                 shape=(len(chambers),len(costs)))
    print("split",E,"rays/min²",len(rays),m2,"dirs/cuts/vertices/chambers/cells",
          (len(dirs),len(cut),len(vs),len(chambers),len(costs)),flush=True)
    cf=np.array([float(x) for x in costs]);rhs=np.ones(M.shape[0])
    lp=linprog(cf,A_ub=-M,b_ub=-rhs,bounds=(0,None),method="highs")
    assert lp.success
    q=10**9
    yy=np.array([max(0,floor(-x*q)) for x in lp.ineqlin.marginals],dtype=np.int64)
    used=M.astype(np.int64).T@yy
    scale=max([F(q)]+[F(int(u))/f for u,f in zip(used,costs)])
    bound=F(int(sum(yy)))/scale
    print("affine-independent exact lower",bound,float(bound),flush=True)
    if bound>=F(1,2):return
    for name,obj in [("normalized",cf),("regular",np.array(pc))]:
        fit=milp(obj,integrality=np.ones(len(cf)),bounds=Bounds(0,1),
                 constraints=LinearConstraint(M,1,np.inf),
                 options={"time_limit":36,"mip_rel_gap":0})
        if fit.x is None:
            print(name,fit.message,flush=True);continue
        sel=np.flatnonzero(fit.x>.5)
        assert min(np.asarray(M[:,sel].sum(axis=1)).ravel())>=1
        spend={}
        for j in sel:
            d=dirs[colDir[j]];spend[d]=spend.get(d,F(0))+costs[j]
        print(name,"exact shadow fractions",spend,"sum",sum(spend.values()),
              "regular ratio",sum(pc[j] for j in sel),"solver LB",fit.mip_dual_bound,flush=True)

for E in [(0,1,-1),(-1,1,1),(-2,1,-1)]:
    experiment(8,E,True)
```
