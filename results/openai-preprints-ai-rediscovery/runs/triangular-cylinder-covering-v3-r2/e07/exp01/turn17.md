```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, sqrt, pi, acos
import numpy as np
from scipy.optimize import minimize

# Test full-cover exclusions on the regular-metric splits, without fixing
# even one retained base or axis. A ball chord kernel of radius R has mass
# pi*R^2, and its marginal on EVERY two-plane through its center is exactly
# area on the disk. Consequently the mass lost to one violated facet, or
# to a PAIR of violated facets, is an ordinary planar disk-clipping problem.
# Bound the mass of the union of violations from above by singles minus
# the pair intersections on a maximum-weight spanning tree: at each point
# the violated facets induce a forest with at most (#violations - 1) edges.
# This recovers almost coplanar split facets without double-charging them.
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d,signed=False):
    g=reduce(gcd,d,0)
    if not g:return None
    if not signed and next(x for x in d if x)<0:g=-g
    return tuple(x//g for x in d)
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
def setup(N,e):
    V=[e,tuple(-z for z in e),(N,0,0),(0,N,0),(0,0,N)]
    P=set()
    for a,b,c in combinations(V,3):
        n=cross(sub(b,a),sub(c,a))
        if not any(n):continue
        ss=[dot(n,sub(v,a)) for v in V]
        if min(ss)<0<max(ss):continue
        if max(ss)>0:n=tuple(-z for z in n)
        P.add(prim(n+(dot(n,a),),True)) # outward normals: n*x <= last
    P=sorted(P)
    rays={prim(cross(p[:3],q[:3])) for p,q in combinations(P,2)}-{None}
    def sq(d):
        k=max(range(3),key=lambda j:abs(d[j]))
        h=hull(tuple(d[k]*v[i]-d[i]*v[k] for i in range(3) if i!=k) for v in V)
        # determinant of physical L is 2. Thus area is twice chart area
        # corrected by the physical norm, and divided by N².
        z=F(sum(det(a,b) for a,b in zip(h,h[1:]+h[:1])),abs(d[k])*N*N)
        return z*z/(dot(d,d)+sum(d)**2)
    A2,d=min((sq(d),d) for d in rays)
    n=np.array([p[:3] for p in P],float);h=np.array([p[3]/N for p in P])
    gram=n@n.T-n.sum(axis=1)[:,None]*n.sum(axis=1)[None,:]/4
    lens=np.sqrt(gram.diagonal())
    cs=np.clip(gram/lens[:,None]/lens[None,:],-1,1)
    pairs=[(i,j,cs[i,j],acos(cs[i,j]),sqrt(max(0,1-cs[i,j]**2)))
           for i,j in combinations(range(len(P)),2)]
    def bound(X,details=False):
        R=X[3]
        if R<=0 or R>2:return -10.
        dist=(h-n@X[:3])/lens
        if min(dist)<0:return -2.+min(dist)
        a=[acos(min(1,z/R)) for z in dist]
        w=[sqrt(max(0,R*R-z*z)) for z in dist]
        cap=[R*R*t-z*u for t,z,u in zip(a,dist,w)]
        joint=[]
        for i,j,c,g,s in pairs:
            if a[i]+a[j]<=g or min(a[i],a[j])==0:continue
            if g<=abs(a[i]-a[j])+1e-14:overlap=min(cap[i],cap[j])
            else:
                x,y=dist[i],dist[j]
                overlap=(R*R*(a[i]+a[j]-g)
                         -x*(w[i]-(y-c*x)/s)-y*(w[j]-(x-c*y)/s))/2
            joint.append((max(0.,min(cap[i],cap[j],overlap)),i,j))
        par=list(range(len(P)))
        def find(i):
            while par[i]!=i:i=par[i]
            return i
        mass=pi*R*R-sum(cap)
        tree=[]
        for val,i,j in sorted(joint,reverse=True):
            ii,jj=find(i),find(j)
            if ii!=jj:
                par[ii]=jj;mass+=val;tree.append((i,j))
        return (mass,tree) if details else mass
    return A2,d,P,bound

def run(N,e):
    A2,d,P,bound=setup(N,e)
    # Centers are simplex coords in units of N, R in physical units.
    # This entire optimizer is exploratory. Rational certificates for
    # positive margins can use inner and outer rational disk polygons.
    starts=[[.25,.25,.25,.42],[.22,.24,.25,.48],[.27,.20,.27,.39]]
    best=-1
    for st in starts:
        fit=minimize(lambda x:-bound(x),st,method="Nelder-Mead",
                     options={"maxiter":550,"xatol":1e-8,"fatol":1e-13})
        if -fit.fun>best:best=-fit.fun;pt=fit.x
    rat=[F(round(x*10000),10000) for x in pt]
    m,tree=bound(np.array(rat,float),True)
    ratio=m/sqrt(A2)
    print("N,e",N,e,"minimum physical shadow squared",A2,"ray",d,
          "kernel/Min",round(ratio,9),"center + radius, units N",list(map(str,rat)),
          "tree",tree,flush=True)
    return ratio
for N in [32,16,10,8,6]:
    for e in [(1,-1,1),(1,-1,-1),(2,-1,0),(2,-1,1),(1,-2,2)]:
        run(N,e)
```
