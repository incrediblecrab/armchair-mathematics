```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

# Test all five angles continuously at a fixed tilt. Enclose the unit circle
# in a rational polygon. At every five-tuple of vertices, prescribe all ten
# pair moments g_ij = u_i^T W^2 u_j. Only five Walsh coefficients remain free.
# Interpolating vertex distributions preserves these bilinear moments. On the
# circle, (1 +/- g_ij)^2 - ||W(u_i +/- u_j)||^2 is a square. Thus only the
# other 120 ray inequalities need to hold at the outer polygon vertices.
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=int)
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(k for k in h if k)>0:
                rays.add(h)
R = np.array(sorted(rays))
R = R[np.count_nonzero(R,axis=1)>2]
A = abs(S@R.T).T
pairs = list(it.combinations(range(5),2))
E = np.array([np.ones(16,int), *(S[:,i]*S[:,j] for i,j in pairs)])
Q = np.array([np.prod(S[:,ix],axis=1) for ix in it.combinations(range(5),4)])
walsh = np.vstack([E,Q])
assert R.shape==(120,5) and np.array_equal(walsh@walsh.T,16*np.eye(16))
G = np.vstack([A,np.eye(16,dtype=int)])
GE,GQ = G@E.T/16, G@Q.T/16
B = np.c_[-GQ,np.ones(len(G))]
cost = np.r_[np.zeros(5),-1.]
opts = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)
rng = np.random.default_rng(202612043)
start = time.monotonic()

def numeric(u,a2):
    b2=1-a2
    g=np.r_[1., [a2*u[i,0]*u[j,0]+b2*u[i,1]*u[j,1] for i,j in pairs]]
    x,y=(R@u).T
    target=np.r_[np.sqrt(a2*x*x+b2*y*y), np.zeros(16)]
    z=linprog(cost,A_ub=B,b_ub=GE@g-target,bounds=[(None,None)]*6,
              method="highs-ds",options=opts)
    if not z.success:
        raise RuntimeError(z.message)
    return z.x[-1], z.x[:5]

def coords(n):
    qs=[F(2*i-n,n) for i in range(n+1)]
    return [((1-q*r)/(1+q*r),(q+r)/(1+q*r)) for q,r in zip(qs,qs[1:])]

def polygon_test(a2,n):
    pts=coords(n)
    L=math.lcm(*(x.denominator for pt in pts for x in pt))
    T=np.array([[int(L*x) for x in p] for p in pts],dtype=object)
    Tf=np.array(pts,float)
    c,d=a2.numerator,a2.denominator-a2.numerator
    D=a2.denominator*L*L
    gg=c*np.outer(T[:,0],T[:,0])+d*np.outer(T[:,1],T[:,1])
    K0=2**44
    K=16*D*K0
    count,least=0,float("inf")
    for ids in it.combinations_with_replacement(range(n),5):
        if ids>tuple(n-1-i for i in reversed(ids)):
            continue  # simultaneous reflection, plus row permutations
        if time.monotonic()-start>225:
            return ("time budget",count)
        ix=list(ids)
        u=Tf[ix]
        slack,q=numeric(u,float(a2))
        if slack < -1e-10:
            unit=u/np.linalg.norm(u,axis=1)[:,None]
            return ("outer tuple not covered",count,ids,round(slack,10),
                    "at radially projected unit tuple",round(numeric(unit,float(a2))[0],10))
        moments=np.array([D,*[gg[ids[i],ids[j]] for i,j in pairs]],dtype=object)
        qr=np.array([round(F(float(v))*K0) for v in q],dtype=object)
        N=K0*(E.T@moments)+D*(Q.T@qr)
        assert np.array_equal(E@N,16*K0*moments)
        x,y=(R@T[ix]).T
        squared=D*(A@N)**2-K*K*(c*x*x+d*y*y)
        if min(N)<0 or min(squared)<0:
            return ("exact reconstruction unresolved",count,ids,slack)
        least=min(least,slack)
        count+=1
    return ("CERTIFIED ALL FIVE UNIT DIRECTIONS",count,"minimum numerical clearance",least)

for a2 in [F(16,25),F(144,169),F(441,841),F(20449,21025)]:
    for n in (4,6,8,12,16,24):
        ans=polygon_test(a2,n)
        print("a^2",str(a2),"polygon vertices modulo sign",n,ans,flush=True)
        if ans[0].startswith("CERTIFIED") or time.monotonic()-start>195:
            break
    if time.monotonic()-start>195:
        break

# Distinguish an outer-polygon obstruction from failure of this stronger
# moment prescription on genuine two-pair seeds. Neither is a Bell violation.
for t in (0.75,5/12,0.125,0.02,0.001):
    if time.monotonic()-start>250:
        break
    margins=[]
    for j in range(160):
        a,c,f=rng.uniform(-np.pi/2,np.pi/2,3)
        if j%2:
            a,c=np.arctan(t**rng.uniform(0,2,2)*np.tan([a,c]))
        partner=lambda x: math.atan2(t*t*math.cos(x),-math.sin(x))
        ang=np.array([a,partner(a),c,partner(c),f])
        u=np.column_stack([np.cos(ang),np.sin(ang)])
        margins.append(numeric(u,1/(1+t*t))[0])
    print("actual paired seeds, tilt",t,"ten-moment clearance min/median/max",
          np.quantile(margins,[0,.5,1]).tolist(),
          "negative below -1e-9",sum(v < -1e-9 for v in margins),flush=True)
```
