```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, sqrt, lcm, floor
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def canon(v):
    g=reduce(gcd,v,0)
    if not g: return None
    if next(x for x in v if x)!=abs(next(x for x in v if x)): g=-g
    return tuple(x//g for x in v)
def facet(a,b,c):
    n=cross(sub(b,a),sub(c,a))
    return canon((*n,-dot(n,a)))
def intersect(p,q,r):
    a,b,c=p[:3],q[:3],r[:3]
    u,v,w=cross(b,c),cross(c,a),cross(a,b)
    h=dot(a,u)
    if not h: return None
    s=1 if h>0 else -1
    t=tuple(-s*(p[3]*u[i]+q[3]*v[i]+r[3]*w[i]) for i in range(3))+(abs(h),)
    g=reduce(gcd,t)
    return tuple(x//g for x in t)
def chart(v,d):
    k=max(range(3),key=lambda j:abs(d[j]))
    return tuple(F(v[i]*d[k]-v[k]*d[i],v[3]*d[k]) for i in range(3) if i!=k)
def area2(pts):
    pts=sorted(set(pts))
    if len(pts)<3: return F(0)
    def half(it):
        out=[]
        for c in it:
            while len(out)>=2:
                a,b=out[-2:]
                if (b[0]-a[0])*(c[1]-a[1])>(b[1]-a[1])*(c[0]-a[0]): break
                out.pop()
            out.append(c)
        return out
    h=half(pts)[:-1]+half(reversed(pts))[:-1]
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(h,h[1:]+h[:1])))
def investigate(N,E):
    V=[(0,0,0),(N,0,0),(0,N,0),(0,0,N),E]
    W=[(*v,1) for v in V]
    dirs=list(dict.fromkeys(canon(sub(b,a)) for a,b in combinations(V,2)))
    planes={facet(*t) for t in combinations(V,3)}-{None}
    facets=[]
    for p in planes:
        s=[dot(p,v) for v in W]
        if min(s)>=0: facets.append(p)
        elif max(s)<=0: facets.append(tuple(-x for x in p))
    # Relative barycentric half-levels in both the unsplit and displaced tetrahedra.
    for T in (V[:4],[E,*V[1:4]]):
        bary=[]
        for i in range(4):
            p=facet(*(v for j,v in enumerate(T) if i!=j))
            z=dot(p,(*T[i],1))
            bary.append(tuple(F(t,z) for t in p))
        for I in [(i,) for i in range(4)]+[(0,i) for i in (1,2,3)]:
            p=[2*sum(bary[i][j] for i in I)-int(j==3) for j in range(4)]
            g=lcm(*(v.denominator for v in p))
            planes.add(canon(tuple(int(g*v) for v in p)))
    cut=sorted(p for p in planes if any(dot(p[:3],d)==0 for d in dirs)
               and min(dot(p,v) for v in W)<0<max(dot(p,v) for v in W))
    pp=sorted(set(cut)|{canon(p) for p in facets})
    verts=set()
    for ps in combinations(pp,3):
        v=intersect(*ps)
        if v and all(dot(p,v)>=0 for p in facets): verts.add(v)
    vs=sorted(verts)
    sign=np.array([[int(np.sign(dot(p,v))) for v in vs] for p in cut],dtype=np.int8)
    masks=[sum(1<<j for j,p in enumerate(cut) if dot(p[:3],d)==0) for d in dirs]
    regions=[{} for d in dirs]
    rows=set()
    def visit(j,ids,mask):
        if j==len(cut):
            row=[]
            for di,m in enumerate(masks):
                k=mask&m
                regions[di].setdefault(k,set()).update(ids)
                row.append((di,k))
            rows.add(tuple(row))
            return
        s=sign[j,ids]
        if np.any(s<0): visit(j+1,ids[s<=0],mask)
        if np.any(s>0): visit(j+1,ids[s>=0],mask|(1<<j))
    visit(0,np.arange(len(vs)),0)
    costs=[]; keys={}; bright=[]
    for i,d in enumerate(dirs):
        pr=[chart(v,d) for v in vs]
        whole=area2(chart(v,d) for v in W)
        bright.append(whole*max(map(abs,d)))
        total=F(0)
        for k,ids in regions[i].items():
            a=area2(pr[t] for t in ids)/whole
            assert a>0
            keys[(i,k)]=len(costs); costs.append(a); total+=a
        assert total==1
    rows=sorted(rows)
    ix=[keys[k] for r in rows for k in r]
    M=csr_matrix((np.ones(len(ix)),ix,np.arange(0,len(ix)+1,len(dirs))),
                 shape=(len(rows),len(costs)))
    cf=np.array([float(t) for t in costs])
    lp=linprog(cf,A_ub=-M,b_ub=-np.ones(len(rows)),bounds=(0,None),method="highs")
    # Convert the dual witness to a rigorously feasible rational one.
    q=10**8
    yy=[max(0,floor(-v*q)) for v in lp.ineqlin.marginals]
    used=[0]*len(costs)
    for r,y in zip(rows,yy):
        for k in r: used[keys[k]]+=y
    scale=max([F(q)]+[F(u)/c for u,c in zip(used,costs)])
    lower=F(sum(yy))/scale
    def solve(c):
        return milp(c,integrality=np.ones(len(c)),bounds=Bounds(0,1),
                    constraints=LinearConstraint(M,1,np.inf),
                    options={"time_limit":6,"mip_rel_gap":0})
    fit=solve(cf)
    def selected(fit):
        return [i for i,x in enumerate(fit.x) if x>.5]
    S=selected(fit)
    assert np.min(np.asarray(M[:,S].sum(axis=1)))>=1
    # Regular-seed metric in simplex coordinates: G=I+11^T.
    # Twice brightness, divided by the common determinant factor, is
    # twice chart area * |d_k| / sqrt(d^T G d).
    def len2(d): return dot(d,d)+sum(d)**2
    rays={canon(cross(p[:3],r[:3])) for p,r in combinations(facets,2)}-{None}
    def br2(d):
        return (area2(chart(v,d) for v in W)*max(map(abs,d)))**2/len2(d)
    m2=min(map(br2,rays))
    phys=cf.copy()
    for (i,k),j in keys.items():
        phys[j]*=sqrt(bright[i]**2/len2(dirs[i])/m2)
    reg=solve(phys)
    print("E",E,"facets/cuts/chambers/cells",(len(facets),len(cut),len(rows),len(cf)),
          "affine-free LP certified",str(lower),"integral feasible",str(sum(costs[j] for j in S)),
          "MIP lower",round(fit.mip_dual_bound,8),"regular min squared",str(m2),
          "regular integral",round(reg.fun,8),"regular MIP lower",round(reg.mip_dual_bound,8),
          flush=True)

for split in [(-1,1,1),(-1,1,2),(1,1,-2),(-2,1,-1),(0,1,-1)]:
    investigate(8,split)
```
