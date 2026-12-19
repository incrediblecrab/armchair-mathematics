```python
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Try to remove the rank cutoff entirely for bounded final degree.
# A certificate apportions each vertex charge equally among its direct
# incidences. It checks every possible direct edge and every direct isolate.
# Thus multiplicities, parity, graphicality, and cycle rank need no cutoff.
U = 10**8
M = 10**6
def ceil(x):
    return -((-x.numerator)//x.denominator)
@lru_cache(None)
def root(d):
    return isqrt(U*U//d)

# Independent center choices, with probability x at i and y at j.
# For a>0, AM-GM bounds a product of a neighbor terms by the average
# of their a-th powers. Apply it both to the probability of no center
# neighbor and to the integral formula for E[1/(1+number of center
# neighbors)]. These are one-sided contributions per oriented incidence.
@lru_cache(None)
def expected(a,x,y):
    attach=(1-x)*(1-(1-y)**a)/a
    reciprocal=(1-(1-y)**(a+1))/((a+1)*y) if y else F(1)
    return attach,2*x*reciprocal/a

def run(D,deadline):
    rows=[(c,b,a) for c in range(2,D+1) for b in (0,1)
          if 3<=c+b<=D for a in range(c+1)]
    n=len(rows)
    d=np.array([c+b for c,b,a in rows])
    deg=np.array([a for c,b,a in rows])
    active=np.flatnonzero(deg)
    ii,jj=np.triu_indices(len(active))
    ii,jj=active[ii],active[jj]
    iso=np.flatnonzero(deg==0)
    ne=len(ii)
    paircost=np.array([
        ((abs(root(int(d[i]))-root(int(d[j])))+1)**2+U-1)//U
        if d[i]!=d[j] else 0 for i,j in zip(ii,jj)],dtype=np.int64)
    # A column stores outward-rounded per-incidence charges for a low or
    # high neighbor, plus separate charges for isolated endpoints. Constants
    # subtracted from the total are nonnegative and may be discarded here.
    thresholds=[]; low=[]; high=[]; iz=[]; names=[]
    def add(name,j,l,h,z):
        names.append(name);thresholds.append(j)
        low.append(l);high.append(h);iz.append(z)
    specs=[]
    for j in range(4,D+1):
        for x,y in ((F(0),F(1)),(F(1,4),F(1)),(F(1,5),F(2,3))):
            specs.append((j,x,y))
    for x in (F(1,5),F(1,4),F(1,3),F(1,2)):
        specs.append((D+1,x,x))
    pre=[]
    for c,b,a in rows:
        f=c+b
        non=((c-a)*(root(2)+1-root(f))**2+b*(U-root(f))**2+U-1)//U
        r2=a*(U//f)+2*((c-a)*root(2*f)+b*root(f))
        cap=F(c-a,2)
        pinv=F(1,a+1)
        w=F(a,a+1) if a<3 else F(1)
        t=cap+b
        outside=max(0,t-2)
        gain=min(1,max(0,t-1))
        pre.append((a,f,non,r2,cap,pinv,w,t,outside,gain,b))
    for mode in ("H component","radius component"):
        v=[]; z=[]
        for a,f,non,r2,cap,pinv,w,t,outside,gain,b in pre:
            val=non-U*(cap-1+b+w) if mode=="H component" else U*(2-w)-r2
            v.append(ceil(F(val,max(1,a))))
            z.append(ceil(F(val)))
        add(mode,D+1,v,v,z)
    for j,x0,x1 in specs:
        if monotonic()>deadline: return None
        vv=[([],[],[]) for _ in range(4)]
        for a,f,non,r2,cap,pinv,w,t,outside,gain,b in pre:
            x=(x1 if f>=j else x0) if a else F(0)
            base=[non-U*(x*t+(1-x)*outside), U*(1+cap)-r2,
                  U*(1+pinv)-r2, non-U*(cap+b-pinv)]
            for k,(l,h,z) in enumerate(vv):
                z.append(ceil(F(base[k])))
                for y,arr in ((x0,l),(x1,h)):
                    if not a:
                        arr.append(0)
                        continue
                    att,sub=expected(a,x,y)
                    # A noncenter with a center neighbor already has one
                    # direct tree edge. Its nondirect branching improves by
                    # at least clamp(t-1,0,1) conditional on that event.
                    cr=att*(1+gain if k==0 else 1)-sub
                    arr.append(ceil(F(base[k],a)-U*cr))
        for mode,(l,h,z) in zip(("leaf H","radius C","radius p","protected H"),vv):
            add((j,str(x0),str(x1),mode),j,l,h,z)
    low=np.asarray(low,dtype=np.int64)
    high=np.asarray(high,dtype=np.int64)
    iz=np.asarray(iz,dtype=np.int64)
    th=np.asarray(thresholds)[:,None]
    nc=len(names)
    def matrix(indices,cols=None):
        if cols is None: cols=np.arange(nc)
        inds=np.asarray(indices,dtype=np.int64)
        ind=inds[inds<ne]
        i,j=ii[ind],jj[ind]
        cl=cols[:,None]
        v=np.where(d[j]>=th[cols],high[cl,i],low[cl,i])
        v+=np.where(d[i]>=th[cols],high[cl,j],low[cl,j])
        v+=paircost[ind]
        oth=iso[inds[inds>=ne]-ne]
        return np.hstack((v,iz[cl,oth])).T
    # Constraint generation. The solver merely proposes mixture weights;
    # every one of the integer edge and isolate inequalities is rechecked.
    init=np.flatnonzero((ii==jj)|(ii==active[0])|(jj==active[-1]))
    selected=set(map(int,init))
    selected.update(range(ne,ne+len(iso)))
    total=ne+len(iso)
    for iteration in range(100):
        if monotonic()>deadline: return None
        sel=sorted(selected)
        A=matrix(sel)/U
        sol=linprog([0.0]*nc+[1.0],A_ub=np.column_stack((A,-np.ones(len(A)))),
                    b_ub=np.zeros(len(A)),A_eq=[[1.0]*nc+[0.0]],b_eq=[1.0],
                    bounds=[(0,1)]*nc+[(None,None)],method="highs")
        if not sol.success: return ("LP failure",sol.message)
        coef=np.clip(np.rint(M*sol.x[:nc]).astype(np.int64),0,M)
        coef[np.argmax(coef)]+=M-int(coef.sum())
        assert np.min(coef)>=0 and coef.sum()==M
        col=np.flatnonzero(coef)
        residual=np.empty(total,dtype=np.int64)
        for t in range(0,total,2048):
            ix=np.arange(t,min(total,t+2048))
            residual[ix]=matrix(ix,col)@coef[col]
        worst=int(residual.max())
        idx=int(residual.argmax())
        label=(rows[ii[idx]],rows[jj[idx]]) if idx<ne else ("isolate",rows[iso[idx-ne]])
        if worst<=0:
            return ("CERTIFIED",str(F(worst,M*U)),label,ne,len(iso),
                    [(names[i],int(coef[i])) for i in col])
        order=np.argsort(residual)[::-1]
        new=[int(i) for i in order[:100] if residual[i]>0 and int(i) not in selected]
        if not new:
            return ("not certified",str(F(worst,M*U)),label,ne,len(iso))
        selected.update(new)
    return ("iteration limit",)

start=monotonic()
for D in (6,8,10,12,16,20,24,32):
    result=run(D,start+235)
    print("unbounded rank, maximum final degree <=",D,result,"seconds",
          round(monotonic()-start,2),flush=True)
    if result is None or result[0]!="CERTIFIED": break
```
