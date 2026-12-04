```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

# Cover a continuous tilt interval AND every fifth direction for the tight
# pairs (e1,e2), ((a,b),(a,-b)). Use rational Bernstein control points in
# two parameters. Unlike independent perturbation bounds, this keeps the
# dependence between the tilt and the paired rows.
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=int)
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for s in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,s))
            if next(v for v in h if v)>0:
                rays.add(h)
R = np.array(sorted(rays))
A = abs(R@S.T)
support = [tuple(np.flatnonzero(h)) for h in R]
wi = [()] + list(it.combinations(range(5),2)) + list(it.combinations(range(5),4))
W = np.array([np.prod(S[:,ix],axis=1,dtype=int) for ix in wi])
assert A.shape==(140,16) and np.array_equal(W@W.T,16*np.eye(16,dtype=int))
started = time.monotonic()
stats = Counter()

# (a,b)=((1-q²)/(1+q²),2q/(1+q²)); the fifth row (c,d) has parameter p.
# Each required function factors into a function of q and a function of p.
# Degree 6 in q clears (1+q²)^3; degree 2 in p clears (1+p²).
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return tuple(v)

def poly(i,j,k):
    v=(1,)
    for f,n in [((1,0,-1),i),((0,2),j),((1,0,1),k-i-j)]:
        for _ in range(n):
            v=mul(v,f)
    return v

@lru_cache(None)
def controls(l,r,k):
    deg=2*k
    exps=[(0,0),*(pair for n in range(1,k+1) for pair in [(n,0),(0,n)])]
    cv=[]
    for j in range(deg+1):
        m=[sum(F(math.comb(i,h)*math.comb(j,h),math.comb(deg,h))
               *l**(i-h)*(r-l)**h for h in range(min(i,j)+1)) for i in range(deg+1)]
        vals=[sum(a*b for a,b in zip(m,poly(i,h,k))) for i,h in exps]
        assert vals[0]>0
        cv.append(tuple(x/vals[0] for x in vals[1:]))
    return tuple(cv)

@lru_cache(None)
def model(extra):
    pairs=((0,1),(2,3))+tuple((i,4) for i in extra)
    I=[0]+[wi.index(e) for e in pairs]
    J=[i for i in range(16) if i not in I]
    keep=np.array([sp not in pairs for sp in support])
    G=np.vstack([A[keep], np.eye(16,dtype=int)])
    return J, W[I], R[keep], G, np.c_[-G,np.ones(len(G))]

@lru_cache(maxsize=40000)
def vertex(qv,pv,extra):
    if time.monotonic()-started>245:
        raise TimeoutError
    a,b,a2,b2,a3,b3=qv
    c,d=pv
    # These are CONTROL values, not evaluations of multiplicative identities;
    # e.g. a2 is the Bernstein control of a², NOT a*a.
    xyz=[(a,0),(0,b),(a2,b2),(a2,-b2),(a*c,b*d)]
    cross=[a2*c,b2*d,a3*c+b3*d,a3*c-b3*d]
    mom=[F(1),F(0),a2-b2,*(cross[i] for i in extra)]
    J,E,H,G,B=model(extra)
    L=math.lcm(*(F(v).denominator for row in xyz for v in row))
    X,Y=(H@np.array([[int(v*L) for v in row] for row in xyz],dtype=object)).T
    nums=np.r_[X*X+Y*Y,np.zeros(16,dtype=object)]
    norms=np.sqrt(np.array([n/(L*L) for n in nums],float))
    fit=linprog(np.r_[np.zeros(16),-1.],A_ub=B,b_ub=-norms,
                A_eq=np.c_[E,np.zeros(len(E))],b_eq=list(map(float,mom)),
                bounds=[(None,None)]*17,method="highs-ds",
                options=dict(primal_feasibility_tolerance=1e-10,
                             dual_feasibility_tolerance=1e-10))
    if not fit.success or fit.x[-1]<-1e-9:
        return False
    dm=math.lcm(*(v.denominator for v in mom))
    mi=np.array([int(v*dm) for v in mom],dtype=object)
    free=W[J]@fit.x[:16]
    for bits in (32,48,64):
        k=1<<bits
        qr=np.array([round(F(float(v))*k) for v in free],dtype=object)
        N=k*(E.T@mi)+dm*(W[J].T@qr)
        K=16*dm*k
        assert np.array_equal(E@N,16*k*mi)
        y=G@N
        if min(y)>=0 and min((L*y)**2-K*K*nums)>=0:
            stats["verified control distributions"]+=1
            return True
    stats["unresolved reconstruction"]+=1
    return False

# Normalized rational Bernstein weights are D_i B_i / sum D_i B_i for
# either parameter. Their products interpolate all xyz and all prescribed
# moments exactly. Triangle inequality covers each retained ray. Exempted
# e_i +/- e_j are covered at every actual unit tuple by
# (1 +/- g_ij)^2 - ||W(u_i +/- u_j)||² = (u_i^T diag(b²,a²)u_j)^2.
def box(l,r,s,t,level=0):
    qctrl=controls(l,r,3)
    pctrl=controls(s,t,1)
    qm,pm=(l+r)/2,(s+t)/2
    contacts={0:F(1),1:F(0),2:-qm,3:qm}
    near=sorted(range(4),key=lambda i:abs(contacts[i]-pm))
    mandatory=tuple(sorted(i for i,v in contacts.items()
                           if (i!=3 and s<=v<=t) or (i==3 and max(l,s)<=min(r,t))))
    choices=[mandatory,(),(near[0],),tuple(sorted(near[:2])),(near[1],),
             *it.combinations(range(4),2), (0,1,3),(1,2,3),(0,1,2,3)]
    choices=list(dict.fromkeys(choices))
    # Process the four endpoint controls first to reject poor choices cheaply.
    order=[(i,j) for i in (0,6,3,1,5,2,4) for j in (0,2,1)]
    for ex in choices:
        if all(vertex(qctrl[i],pctrl[j],ex) for i,j in order):
            return [(l,r,s,t,ex)]
    if level>=8:
        return []
    # First try splitting along the parameter whose interval is larger
    # relative to the tilt scale; retry the other direction if needed.
    along_q=(r-l)*3>t-s
    for qsplit in [along_q,not along_q]:
        u,v=(l+r)/2,(s+t)/2
        tiles=[(l,u,s,t),(u,r,s,t)] if qsplit else [(l,r,s,v),(l,r,v,t)]
        a=box(*tiles[0],level+1)
        if a:
            b=box(*tiles[1],level+1)
            if b:
                return a+b
    return []

complete=[]
try:
    for low,high in [(F(1,4),F(1,2)),(F(1,8),F(1,4)),(F(1,16),F(1,8)),
                     (F(1,32),F(1,16)),(F(1,64),F(1,32)),(F(1,128),F(1,64))]:
        cover=[]
        failed=[]
        for i in range(2):
            l,r=low+(high-low)*i/2,low+(high-low)*(i+1)/2
            for j in range(4):
                z=box(l,r,F(j,4),F(j+1,4))
                if not z:
                    failed.append((l,r,j))
                cover.extend(z)
        area=sum((r-l)*(t-s) for l,r,s,t,e in cover)
        print("q band",str(low),str(high),"exactly covered parameter area",str(area),
              "of",str(high-low),"boxes",len(cover),"failed tiles",failed,
              "reserve statistics",dict(stats),flush=True)
        if not failed:
            assert area==high-low
            complete.append((low,high))
            print("EXACT optimum 1, all fifth angles; b/a from",
                  str(2*low/(1-low**2)),"through",str(2*high/(1-high**2)),flush=True)
        else:
            break
except TimeoutError:
    print("time budget; no conclusion for the unfinished band",flush=True)
print("completed bands",[(str(l),str(r)) for l,r in complete],
      "control cache",vertex.cache_info(),flush=True)
```
