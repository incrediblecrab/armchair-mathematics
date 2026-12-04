```python
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# For ALL metrics, not just diagonal ones: write X,S,W for the images
# of the coordinate vectors, a=4|S|², b=4|W|². All four 2X±S±W
# have length <=1. Take independent signs U,V of means 2k,2l.
# Expanding E|2X+US+VW|² bounds 4|X+kS+lW|² by
# 1-(1-4k²)a/4-(1-4l²)b/4. The diagonal metric realizes equality
# simultaneously for the entire slope square. Thus boxes in (a,b)
# suffice to certify a mesh exclusion for every invertible L.
S,W="S","W"
slopes=[F(i,4) for i in range(-2,3)]
ds=[S,W]+list(product(slopes,repeat=2))
T=[(F(x),F(s),F(w)) for x,s,w in
   [(1,1,0),(1,-1,0),(-1,0,1),(-1,0,-1)]]

def image(d,x,s,w):
    if d==S: return x,w
    if d==W: return x,s
    k,l=d
    return s-k*x,w-l*x

def hull(points):
    def chain(ps):
        h=[]
        for x,y in ps:
            while len(h)>1:
                (u,v),(s,t)=h[-2:]
                if (s-u)*(y-v)>(t-v)*(x-u): break
                h.pop()
            h.append((x,y))
        return h[:-1]
    ps=sorted(set(points))
    return chain(ps)+chain(ps[::-1])

def clip(ps,j,c,t):
    out=[]
    for p,q in zip(ps,ps[1:]+ps[:1]):
        a=t*(p[j]-c); b=t*(q[j]-c)
        if a>=0: out.append(p)
        if a*b<0:
            out.append(tuple((a*v-b*u)/(a-b) for u,v in zip(p,q)))
    return out

def mesh(n):
    grid=[F(i,n) for i in range(-2*n,2*n+1)]
    def lines(sign):
        return sorted({(k,b) for k,b in product(slopes,grid)}|
                      {(F(sign*t,2),F(t,2)) for t in [-1,1]})
    sl,wl=lines(1),lines(-1)
    events={v for v in grid if -1<=v<=1}
    for ll in (sl,wl):
        for (u,p),(v,q) in combinations(ll,2):
            if u!=v:
                z=(p-q)/(v-u)
                if -1<z<1: events.add(z)
    ev=sorted(events)
    cols={}; rowset=set()
    for x0,x1 in zip(ev,ev[1:]):
        x=(x0+x1)/2
        def strips(ll,h):
            ys=sorted({k*x+b for k,b in ll if -h<=k*x+b<=h})
            return [{k:(n*((p+q)/2-k*x))//1 for k in slopes}
                    for p,q in zip(ys,ys[1:])]
        ix=(n*x)//1
        for sy,wz in product(strips(sl,(1+x)/2),strips(wl,(1-x)/2)):
            keys=[(0,ix,wz[0]),(1,ix,sy[0])]
            keys.extend((j,sy[k],wz[l]) for j,(k,l) in enumerate(ds[2:],2))
            rowset.add(tuple(cols.setdefault(key,len(cols)) for key in keys))
    rows=sorted(rowset)
    shadows=[hull([image(d,*p) for p in T]) for d in ds]
    areas=[]; labels=[]
    for j,u,v in cols:
        p=shadows[j]
        for t,h in enumerate((u,v)):
            p=clip(clip(p,t,F(h,n),1),t,F(h+1,n),-1)
        a=abs(sum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1])))/2
        assert isinstance(a,F) and a>0
        areas.append(a); labels.append(j)
    A=csr_matrix((np.ones(len(rows)*len(ds)),np.array(rows).ravel(),
                  np.arange(0,(len(rows)+1)*len(ds),len(ds))),
                 shape=(len(rows),len(cols)))
    return rows,areas,labels,A

def price_lower(d,box):
    a,A,b,B=box
    if d==S: h=A/4
    elif d==W: h=B/4
    else:
        k,l=d
        h=(4-a*(1-4*k*k)-b*(1-4*l*l))/16
    den=10**6
    return F(isqrt((den**2*h.denominator)//h.numerator),den)

def run(n):
    rows,areas,labels,A=mesh(n)
    print("mesh",n,"axes",len(ds),"rows/columns",A.shape,flush=True)
    rhs=-np.ones(len(rows))
    def solve(box):
        p=[price_lower(d,box) for d in ds]
        cap=[z*p[j] for j,z in zip(labels,areas)]
        res=linprog(np.array(cap,float),A_ub=-A,b_ub=rhs,bounds=(0,None),method="highs")
        assert res.success,res.message
        if res.fun<2-1e-8: return False,res.fun
        pos=[(i,-v) for i,v in enumerate(res.ineqlin.marginals) if v < -1e-11]
        for rationalize in [lambda v:F(round(v*10**9),10**9),
                            lambda v:F(float(v)).limit_denominator(10**6)]:
            weights=[(i,rationalize(v)) for i,v in pos]
            mass=sum(y for i,y in weights)
            load=[F(0)]*len(cap)
            for i,y in weights:
                for j in rows[i]: load[j]+=y
            # Normalize the candidate dual measure to exactly 2.
            if mass>0 and all(2*x<=mass*c for x,c in zip(load,cap)):
                return True,res.fun
        return False,res.fun
    stack=[((F(0),F(1),F(0),F(1)),0)]
    good=[]; bad=[]; calls=0
    while stack and calls<65:
        box,depth=stack.pop()
        ok,val=solve(box); calls+=1
        if ok:
            good.append((box,val))
        elif depth>=8:
            bad.append((box,val))
            break
        else:
            a,A1,b,B=box
            if A1-a>=B-b:
                m=(a+A1)/2
                stack.extend([((a,m,b,B),depth+1),((m,A1,b,B),depth+1)])
            else:
                m=(b+B)/2
                stack.extend([((a,A1,b,m),depth+1),((a,A1,m,B),depth+1)])
        if calls==1: print("root LP",val,"exact certificate",ok,flush=True)
    print("exactly certified boxes",len(good),"remaining",len(stack),
          "unresolved leaf",bad,"all metrics excluded",not stack and not bad,flush=True)
    if bad:
        (a,A1,b,B),_=bad[0]
        u=(a+A1)/2; v=(b+B)/2
        print("true midpoint metric (prices rounded down)",(u,v),solve((u,u,v,v)),flush=True)

for n in [2,4,6]:
    run(n)
```
