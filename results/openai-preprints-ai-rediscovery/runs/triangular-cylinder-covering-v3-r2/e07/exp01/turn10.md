```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
from functools import reduce
from math import gcd, lcm, floor, sqrt
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

# Search for projection-overlap savings, with every integer incumbent a
# full spatial cover, not a cover of sampled points. Tile the split body
# by closed tetrahedra. Assign each tile an axis and pay for the UNION of
# its projected polygons with all others assigned that axis. Disconnected
# unions are allowed. The opposite-rail half-level is a mesh plane.
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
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
        for v in it:
            while len(h)>1 and det(sub(h[-1],h[-2]),sub(v,h[-2]))<=0:h.pop()
            h.append(v)
        return h
    return half(S)[:-1]+half(reversed(S))[:-1]
def area(h):return F(sum(det(a,b) for a,b in zip(h,h[1:]+h[:1])),2)
def triang(T,n):
    out=[]
    for base in product(range(n),repeat=3):
        for perm in permutations(range(3)):
            q=list(base);W=[]
            for j in (*perm,None):
                a,b,c=q
                if not n>=a>=b>=c>=0:break
                w=(n-a,a-b,b-c,c)
                # Retain integer coordinates by globally scaling by n.
                W.append(tuple(sum(t*v[k] for t,v in zip(w,T)) for k in range(3)))
                if j is not None:q[j]+=1
            if len(W)==4:out.append(W)
    assert len(out)==n**3
    return out

def overlay(polys):
    # For each membership mask integrate its vertical length exactly.
    # Between consecutive event abscissae all edge heights are affine and
    # their ordering is constant, so midpoint quadrature is exact.
    events={x for h in polys for x,y in h}
    seg=defaultdict(int)
    for i,h in enumerate(polys):
        for p,q in zip(h,h[1:]+h[:1]):
            if p[0]==q[0]:continue
            if p[0]>q[0]:p,q=q,p
            m=F(q[1]-p[1],q[0]-p[0])
            seg[p[0],q[0],m,p[1]-m*p[0]] ^= 1<<i
    edges=[(*s,v) for s,v in seg.items() if v]
    for (a,b,m,c,_),(u,v,k,l,_) in combinations(edges,2):
        if m!=k and max(a,u)<min(b,v):
            x=(l-c)/(m-k)
            if max(a,u)<x<min(b,v):events.add(x)
    events=sorted(events);result=defaultdict(F)
    for a,b in zip(events,events[1:]):
        x=F(a+b,2);ys=defaultdict(int)
        for l,h,m,c,tag in edges:
            if l<x<h:ys[m*x+c]^=tag
        mask=0;last=0
        for y,tag in sorted(ys.items()):
            if mask:result[mask]+=(b-a)*(y-last)
            mask^=tag;last=y
        assert not mask
    assert min(result.values())>0
    return dict(result)

def search(L,p,q,s,tiling,n):
    V=[(0,0,0),(L,0,0),(0,L,0),(p,q,L-s),(p,q,-s)]
    if tiling=="pole":
        macro=[[V[i],V[j],V[3],V[4]] for i,j in [(0,1),(1,2),(2,0)]]
    else:
        # Use different opposite-rail cuts on the two sides of the equator;
        # transverse seam directions in the resulting tiles can be shared.
        macro=[[V[0],V[1],V[2],V[3]],[V[1],V[2],V[0],V[4]]]
    tiles=[t for T in macro for t in triang(T,n)]
    W=[tuple(n*x for x in v) for v in V]
    dirs=[]
    def add(d):
        d=prim(d)
        if d and d not in dirs:dirs.append(d)
    for T in [V]+tiles:
        for a,b in combinations(T,2):add(sub(a,b))
    for i,j in combinations(range(5),2):
        for k,r in combinations([u for u in range(5) if u not in (i,j)],2):
            add(tuple(V[i][t]+V[j][t]-V[k][t]-V[r][t] for t in range(3)))
    fac=[]
    for a,b,c in combinations(W,3):
        h=cross(sub(b,a),sub(c,a));z=[dot(h,sub(v,a)) for v in W]
        if min(z)>=0 or max(z)<=0:fac.append(h)
    assert len(fac)==6
    def br(d):return F(sum(abs(dot(h,d)) for h in fac),2)
    def sq(d):return dot(d,d)+sum(d)**2
    rays={prim(cross(a,b)) for a,b in combinations(fac,2)}-{None}
    for d in sorted(rays):add(d)
    m2=min(br(d)**2/sq(d) for d in rays)
    nt=len(tiles);nd=len(dirs);nx=nt*nd
    masks=[];cost=[];axis=[];polyareas=[]
    for di,d in enumerate(dirs):
        k=max(range(3),key=lambda j:abs(d[j]))
        def chart(v):return tuple(d[k]*v[i]-d[i]*v[k] for i in range(3) if i!=k)
        polys=[hull(chart(v) for v in t) for t in tiles]
        z=overlay(polys);ar=sum(z.values())
        assert 2*ar==abs(d[k])*br(d)
        for mask,a in z.items():
            masks.append(mask);cost.append(a/ar);axis.append(di)
        polyareas.append([area(poly)/ar for poly in polys])
    # x[t,d] is the tile assignment; y[mask,d] >= every x[t,d]
    # occurring in its mask. Only x needs to be integer.
    rr=[];cc=[];data=[];pairs=[];nc=len(cost)
    for t in range(nt):
        rr.extend([t]*nd);cc.extend(range(t*nd,(t+1)*nd));data.extend([-1]*nd)
    for i,(mask,d) in enumerate(zip(masks,axis)):
        while mask:
            b=mask&-mask;t=b.bit_length()-1;mask-=b
            r=nt+len(pairs);j=t*nd+d
            rr.extend([r,r]);cc.extend([j,nx+i]);data.extend([1,-1]);pairs.append((j,i))
    A=coo_matrix((data,(rr,cc)),shape=(nt+len(pairs),nx+nc)).tocsr()
    ub=np.r_[-np.ones(nt),np.zeros(len(pairs))]
    print("body/tiling",L,p,q,s,tiling,n,"tiles/axes/area atoms/implications",
          nt,nd,nc,len(pairs),"minimum doubled brightness squared",m2,flush=True)
    physical=[sqrt(br(d)**2/sq(d)/m2) for d in dirs]
    for mode in ["normalized","physical"]:
        obj=np.r_[np.zeros(nx),[float(c)*(physical[d] if mode=="physical" else 1)
                                for c,d in zip(cost,axis)]]
        lp=linprog(obj,A_ub=A,b_ub=ub,bounds=(0,None),method="highs")
        assert lp.success
        if mode=="normalized":
            # Reconstruct a feasible exact dual: rescale cell prices
            # individually, then use the cheapest assignment of each tile.
            Q=10**11
            yy=[max(0,floor(-v*Q)) for v in lp.ineqlin.marginals[nt:]]
            use=[0]*nc
            for z,(_,i) in zip(yy,pairs):use[i]+=z
            scale=[min(F(1,Q),c/u) if u else F(0) for c,u in zip(cost,use)]
            pay=[F(0)]*nx
            for z,(j,i) in zip(yy,pairs):
                if z:pay[j]+=z*scale[i]
            lb=sum(min(pay[t*nd:(t+1)*nd]) for t in range(nt))
            lattice=lcm(*(z.denominator for z in cost))
            ilb=F(-(-lb*lattice//1),lattice)
            print("normalized LP",lp.fun,"exact dual",lb,"binary lattice lower",ilb,flush=True)
            if ilb>F(1,2):break
        else:print("physical LP",lp.fun,flush=True)
        fit=milp(obj,integrality=np.r_[np.ones(nx),np.zeros(nc)],bounds=Bounds(0,1),
                 constraints=LinearConstraint(A,-np.inf,ub),
                 options={"time_limit":22,"mip_rel_gap":0})
        if fit.x is None:
            print("no incumbent",fit.message,flush=True);continue
        X=fit.x[:nx].reshape(nt,nd)
        assert np.all(X.max(axis=1)>.999)
        ass=X.argmax(axis=1)
        grouped=[sum(1<<int(t) for t in np.flatnonzero(ass==d)) for d in range(nd)]
        spend=[F(0)]*nd
        for mask,c,d in zip(masks,cost,axis):
            if grouped[d]&mask:spend[d]+=c
        gross=sum(polyareas[d][t] for t,d in enumerate(ass))
        print(mode,"full-cover fractions",[(dirs[d],f) for d,f in enumerate(spend) if f],
              "normalized union/gross",sum(spend),gross,"physical ratio",
              sum(float(f)*w for f,w in zip(spend,physical)),"MIP LB",fit.mip_dual_bound,flush=True)

for args in [(12,1,3,2,"pole",2),(12,1,3,2,"equator",2),
             (9,1,1,1,"equator",2),(8,1,2,3,"pole",2)]:
    search(*args)
```
