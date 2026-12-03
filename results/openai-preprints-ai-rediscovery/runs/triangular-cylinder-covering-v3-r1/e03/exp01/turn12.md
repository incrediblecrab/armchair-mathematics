```python
import itertools as it, math, time
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Continuous dual for the tile search. Add the middle-cut planes to the
# density mesh itself: floor(n λ_i) and floor(n(λ_i+λ_j)) determine a cell.
# For all nine axes check pointwise fiber loads on every projected triangle
# by affine interpolation, including one-sided limits at its vertices.
E=list(it.combinations(range(4),2))
P=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
G=[g for g in it.permutations(range(4)) if set(g[:2])=={0,1}]
perms=[tuple(g)+tuple(4+E.index(tuple(sorted((g[i],g[j])))) for i,j in E) for g in G]

def model(n):
    ids={}
    @lru_cache(None)
    def cell(q):
        k=min(tuple(q[i] for i in p) for p in perms)
        if k not in ids: ids[k]=len(ids)
        return ids[k]
    rows=[]; cols=[]; vals=[]; axis=[]; mass={}
    for ax in [0,1,5,6,7]:
        if ax<6:
            i,j=E[ax]; k,l=sorted(set(range(4))-{i,j})
            dom=range(n)
        else:
            (i,j),(k,l)=P[ax-6]; dom=range(-n,n)
        for a,b in it.product(dom,repeat=2):
            # Vertices in units 1/2. The triangle's centroid is (X,Y)/6.
            corners=[(2*a,2*b),(2*a+2,2*b),(2*a+2,2*b+2),(2*a,2*b+2)]
            for h in range(4):
                V=[corners[h],corners[(h+1)%4],(2*a+1,2*b+1)]
                X=sum(x for x,y in V); Y=sum(y for x,y in V)
                if (X+Y if ax<6 else abs(X)+abs(Y))>=6*n: continue
                roots=[]
                if ax<6:
                    lo=0; hi=6*n-X-Y
                    families=[(0,0,1),(1,0,1),(0,1,1),(1,1,1)]
                else:
                    lo=abs(X); hi=6*n-abs(Y)
                    families=[(0,0,1),(1,0,2),(-1,0,2),(0,1,2),(0,-1,2)]
                for A,B,step in families:
                    off=n if ax>=6 and B else 0
                    shift=6*off-A*X-B*Y
                    for d in range(-((shift-lo)//(6*step)),(hi-shift)//(6*step)+1):
                        z=off+d*step
                        roots.append((6*z-A*X-B*Y,
                                      tuple(2*z-A*x-B*y for x,y in V)))
                roots.sort()
                assert roots[0][0]==lo and roots[-1][0]==hi
                R=[{} for _ in V]
                for (u,p),(v,q) in zip(roots,roots[1:]):
                    if u==v:
                        assert p==q
                        continue
                    Z=u+v
                    lam=[0]*4
                    if ax<6:
                        lam[i],lam[j],lam[k],lam[l]=Z,12*n-2*X-2*Y-Z,2*X,2*Y
                        den=12
                    else:
                        lam[i],lam[j],lam[k],lam[l]=Z+2*X,Z-2*X,12*n-Z+2*Y,12*n-Z-2*Y
                        den=24
                    forms=lam+[lam[e]+lam[f] for e,f in E]
                    assert min(lam)>0 and all(z%den for z in forms)
                    c=cell(tuple(z//den for z in forms))
                    for r,small,big in zip(R,p,q):
                        assert big>=small
                        if big>small: r[c]=r.get(c,0)+big-small
                for r in R:
                    if ax==0:
                        for c,z in r.items(): mass[c]=mass.get(c,0)+z
                    if r:
                        row=len(axis); axis.append(ax)
                        for c,z in r.items():
                            rows.append(row); cols.append(c); vals.append(z)
    A=sparse.coo_matrix((vals,(rows,cols)),shape=(len(axis),len(ids))).tocsr()
    m=np.array([mass[i] for i in range(len(ids))])
    assert sum(m)==4*n**3 # lengths doubled, triangle area 1/4, integrate via 3 vertices
    return A,np.array(axis),m

def test(g,n,sq):
    A,ax,m=g
    a,b,p,q=sq
    L=np.sqrt([a,1,1,1,1,b,p,q,q])
    r=linprog(-m,A_ub=A,b_ub=8*n/L[ax],bounds=(0,None),method="highs")
    assert r.success,r.message
    return -r.fun/(24*n**3)
cases={"regular":(1,1,.5,.5),"loose1":(1,1,.625,.5),
       "loose2":(1,1,.75,.5),"loose3":(1,.75,1,.375),"loose4":(1,.5,1,.25),
       "geom1":(1,.5,.625,.375),"geom2":(1,.05,.7375,.2625),
       "geom3":(.25,.25,.875,.125),"geom4":(.01,.01,.995,.005)}
st=time.monotonic()
for n in (2,4,6,8,10,12,16,20):
    g=model(n)
    print(n,g[0].shape,{k:round(test(g,n,v),10) for k,v in cases.items()},
          "seconds",round(time.monotonic()-st,2),flush=True)
    if time.monotonic()-st>145: break
```
