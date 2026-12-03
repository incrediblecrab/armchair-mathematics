```python
# Try a scale-independent cut dual. In barycentric coordinates on the regular
# tetrahedron use a density constant on cells floor(g*lambda_i)=h_i. Saturating
# the two edge marginals gives a feasible matching of full baseline weight in
# every ordinary slice cut. Bound the weight removed by ANY translated square
# by bounding the entire parallel fiber integral, even as the mesh grows.
from itertools import product, combinations
from math import gcd, lcm, sqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def fiber_rows(g,d,lut,nvar):
    # Work in g*lambda. Intercepts on coordinate 0 = 0 are (0,x,y,g-x-y).
    # At a vertex of the order arrangement, all event times have a small
    # common denominator. For walls parallel to the fiber take one-sided limits.
    d=tuple(sorted(d,key=lambda u:-abs(u)))
    A=(0,1,0,-1); B=(0,0,1,-1); C=(0,0,0,g)
    active=[i for i in range(4) if d[i]]
    fixed=[i for i in range(4) if not d[i]]
    levels={i:[(-A[i],-B[i],h-C[i]) for h in range(g+1)] for i in range(4)}
    lines=set()
    def line(a,b,c):
        if not (a or b): return
        f=gcd(gcd(abs(a),abs(b)),abs(c))
        if a<0 or (a==0 and b<0): f=-f
        lines.add((a//f,b//f,c//f))
    for i in fixed:
        for l in levels[i]: line(*l)
    for i,j in combinations(active,2):
        for l,r in product(levels[i],levels[j]):
            line(*(d[j]*a-d[i]*b for a,b in zip(l,r)))
    pts=set()
    D=abs(d[0])
    x0=-g*d[1]*(1 if d[0]>0 else -1)
    y0=-g*d[2]*(1 if d[0]>0 else -1)
    for (a,b,c),(e,f,h) in combinations(lines,2):
        v=a*f-b*e
        if not v: continue
        x=b*h-c*f; y=c*e-a*h
        if v<0: v,x,y=-v,-x,-y
        if not(min(0,x0)*v<=D*x<=max(g*D,x0)*v and
               min(0,y0)*v<=D*y<=max(g*D,y0)*v): continue
        k=gcd(gcd(abs(x),abs(y)),v)
        pts.add((x//k,y//k,v//k))
    P=np.asarray(sorted(pts),dtype=np.int64)
    x,y,v=P.T
    Z=np.array([A[i]*x+B[i]*y+C[i]*v for i in range(4)])
    H=lcm(*(abs(d[i]) for i in active))
    times=np.sort(np.array([(h*v-Z[i])*(H//d[i])
                             for i in active for h in range(g+1)]),axis=0)
    rows=[]
    for signs in product((0,-1),repeat=len(fixed)):
        shift=dict(zip(fixed,signs))
        W=np.zeros((len(v),nvar),dtype=np.int64)
        for t,u in zip(times,times[1:]):
            ij=[(2*H*Z[i]+d[i]*(t+u)+shift.get(i,0))//(2*H*v) for i in range(4)]
            ok=(u>t)
            for s in ij: ok &= (s>=0)&(s<g)
            ids=np.flatnonzero(ok)
            key=lut[tuple(s[ids] for s in ij)]
            assert np.all(key>=0)
            W[ids,key]+=u[ids]-t[ids]
        # All coefficients are exact integers divided by H*v*g here.
        rows.append(W/(H*g*v[:,None]))
    return np.unique(np.round(np.vstack(rows),13),axis=0)

def run(g):
    cells=[h for h in product(range(g),repeat=4) if 1<=g-sum(h)<=3]
    orbits=sorted({tuple(sorted(h)) for h in cells})
    ids={h:i for i,h in enumerate(orbits)}
    lut=np.full((g,)*4,-1,dtype=int)
    vol=np.zeros(len(ids))
    for h in cells:
        i=ids[tuple(sorted(h))]
        lut[h]=i
        vol[i]+= (4 if g-sum(h)==2 else 1)/(6*g**3)
    assert abs(vol.sum()-1/6)<1e-13
    # d=(1+p,1-p,-1+q,-1-q) up to symmetry and rescaling. A mass-one
    # density's fiber price in direction d is 4*sqrt(2)/||d||_2.
    dirs=[(1,-1,0,0),(1,1,-1,-1),(2,0,-1,-1),(3,-1,-1,-1),
          (2,0,1,-3),(3,-1,1,-3)]
    rows=[fiber_rows(g,d,lut,len(ids))*sqrt(sum(x*x for x in d)/2)/4 for d in dirs]
    for name,which in [('all',[1,2,3,4,5]),('mid+med+alt',[1,2,3]),
                       ('mid+fast',[1,4,5]),('no-mid',[2,3,4,5])]:
        edge=rows[0]; extra=np.vstack([rows[i] for i in which])
        U=np.vstack([np.c_[edge,np.zeros(len(edge))],np.c_[extra,-np.ones(len(extra))]])
        res=linprog(np.r_[np.zeros(len(ids)),1.],A_ub=U,
                    b_ub=np.r_[np.ones(len(edge)),np.zeros(len(extra))],
                    A_eq=[np.r_[vol,0.]],b_eq=[1.],bounds=(0,None),method="highs")
        if not res.success: print(g,name,res.message,flush=True);continue
        f=res.x[:-1]
        print("g",g,"orbits",len(f),"loads",[len(r) for r in rows],"menu",name,
              "factor",round(res.fun,9),"individual",np.round([max(r@f) for r in rows],6),
              flush=True)
        if res.fun<=1.00000001:
            print("density",[(h,round(f[i],8)) for i,h in enumerate(orbits)],flush=True)
for g in (2,4,6,8):
    run(g)
```
