```python
import itertools as it, math, time
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Lower-bound the tile LP using a density constant on barycentric grid cells.
# This tests even continuous base choices for the nine axes, not just mesh tiles.
E=list(it.combinations(range(4),2))
P=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
def model(n):
    def key(q):
        return (*sorted(q[:2]),*sorted(q[2:]))
    cells={}
    for s in (1,2,3):
        for a,b,c in it.product(range(n-s+1),repeat=3):
            d=n-s-a-b-c
            if d<0: continue
            k=key((a,b,c,d))
            cells[k]=cells.get(k,0)+(4 if s==2 else 1)
    ids={k:j for j,k in enumerate(cells)}
    mass=np.array(list(cells.values()))/(6*n**3)
    assert abs(sum(mass)-1/6)<1e-10
    rows=[]; cols=[]; vals=[]; axes=[]
    def add(ax,entries):
        if not entries: return
        j=len(axes)
        axes.append(ax)
        for q in entries:
            rows.append(j); cols.append(ids[key(q)]); vals.append(1)
    for ax in [0,1,5]:
        i,j=E[ax]; k,l=sorted(set(range(4))-{i,j})
        for a in range(n):
            for b in range(n-a):
                if ax!=1 and a>b: continue
                # Fixed off-axis floors a,b. The integral is piecewise affine
                # in the sum of their fractional parts; test limits 0,1,2.
                for h in range(3):
                    R=n-a-b-h
                    es=[]
                    for t in range(R):
                        q=[0]*4
                        q[i],q[j],q[k],q[l]=t,R-1-t,a,b
                        es.append(q)
                    add(ax,es)
    for z in [0,1]:
        (i,j),(k,l)=P[z]
        for u in range(-n,n+1):
            for v in range(-n+abs(u),n-abs(u)+1):
                if (z==0 and min(u,v)<0) or (z==1 and u<v): continue
                # t ranges from |u| to n-|v|. Breaks are t=2h±u or
                # t=n-2h±v. Their ordering changes only on u,v integer
                # or u±v=n mod 2 lines; all arrangement vertices are integral.
                es=[]
                for t in range(abs(u),n-abs(v)):
                    q=[0]*4
                    q[i],q[j]=(t+u)//2,(t-u)//2
                    q[k],q[l]=(n-t+v-1)//2,(n-t-v-1)//2
                    es.append(q)
                add(6+z,es)
    A=sparse.coo_matrix((vals,(rows,cols)),shape=(len(axes),len(ids))).tocsr()
    return A,np.array(axes),mass,list(ids)
def test(g,n,squares):
    A,ax,mass,_=g
    a,b,p,q=squares
    lens=np.sqrt([a,1,1,1,1,b,p,q,q])
    r=linprog(-mass,A_ub=A,b_ub=4*n/lens[ax],bounds=(0,None),method='highs')
    assert r.success,r.message
    return -r.fun
cases={
    "regular":(1,1,.5,.5),
    "loose1":(1,1,.625,.5),
    "loose2":(1,1,.75,.5),
    "loose3":(1,.75,1,.375),
    "loose4":(1,.5,1,.25),
    "geom1":(1,.5,.625,.375),
    "geom2":(1,.05,.7375,.2625),
    "geom3":(.25,.25,.875,.125),
    "geom4":(.01,.01,.995,.005)
}
for n in (4,6,8,12,16,20):
    st=time.monotonic()
    g=model(n)
    print(n,g[0].shape,{k:round(test(g,n,v),9) for k,v in cases.items()},
          "seconds",round(time.monotonic()-st,2),flush=True)
```
