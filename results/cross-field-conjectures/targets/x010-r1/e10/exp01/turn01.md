```python
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from random import Random
from math import sqrt, copysign
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Exact outer interval on the rail face. The size-biased rail laws
# 2s*p1 and 2t*p2 each have mass 1 and means 1+3A and 1-A.
def outer(E, r):
    l, h, L, H = E
    h = min(h, (2*r-1)/(r-1))
    L = max(L, (2*r-3)/(3*(r-1)))
    if l > h or L > H:
        return
    a = max(F(0), (l-1)/3, 1-H)
    b = min(F(1,3), (h-1)/3, 1-L)
    c = (l+h-1)/(l*h) + (L+H-1)/(L*H) - 2
    k = 1/(L*H) - 3/(l*h)
    if k > 0:
        a = max(a, -c/k)
    elif k < 0:
        b = min(b, -c/k)
    elif c < 0:
        return
    if a <= b:
        return (l,h,L,H), (a,b)

def chord(l,h,m):
    assert l <= m <= h
    if l == h:
        return [(l,F(1))]
    return [(l,(h-m)/(h-l)), (h,(m-l)/(h-l))]

# Reconstruct a rational dictionary law at an outer endpoint, then
# seek and verify an exact nonnegative spectral-kernel certificate.
def certify(E, r, A):
    B = 1-3*A
    laws = []
    for local in [True,False]:
        p = Counter()
        for k,l,h,m,az,bz in [(1,*E[:2],1+3*A,F(1),F(2)),
                               (3,*E[2:],1-A,F(2,3),F(1))]:
            if local:
                l,h = max(l,az),min(h,bz)
            for z,w in chord(l,h,m):
                p[z-1,k*z-2] += w/(2*z)
        laws.append(p)
    p0,p1 = laws
    m0,m1 = sum(p0.values()),sum(p1.values())
    assert m0 <= 1 <= m1
    t = (1-m0)/(m1-m0) if m1 != m0 else F(0)
    p = {x:(1-t)*p0[x]+t*p1[x] for x in p0.keys()|p1.keys()}
    p = {x:w for x,w in p.items() if w}
    assert all(w>0 for w in p.values()) and sum(p.values())==1
    assert [sum(w*f(u,v) for (u,v),w in p.items()) for f in
            (lambda u,v:u,lambda u,v:v,lambda u,v:u*v,
             lambda u,v:u*u,lambda u,v:v*v)] == [0,0,0,A,B]
    lo = hi = None
    pairs = list(combinations(p,2))
    if A and B:
        for (u,v),(U,V) in pairs:
            d,e = u*U/A,v*V/B
            k,c = 1+d+e, -d-r*e
            if k>0:
                lo = -c/k if lo is None else max(lo,-c/k)
            elif k<0:
                hi = -c/k if hi is None else min(hi,-c/k)
            elif c<0:
                return False
        if lo is not None and hi is not None and lo>hi:
            return False
        q = lo if lo is not None else hi if hi is not None else F(1)
    force = {x:[F(0),F(0)] for x in p}
    for x,y in pairs:
        u,v=x; U,V=y
        k = (q+(q-1)*u*U/A+(q-r)*v*V/B if A and B
             else r if not A else F(1))
        J = p[x]*p[y]*k
        assert J>=0
        for j in (0,1):
            d = J*(x[j]-y[j])
            force[x][j]+=d
            force[y][j]-=d
    assert all(force[x]==[w*x[0],w*r*x[1]] for x,w in p.items())
    return True

# Numerical scouting only for endpoints not settled by exact certificates.
# Every original vertex is a hub, including dynamically excluded vertices.
def knots(E, clip, r):
    l,h,L,H = map(float,E)
    hubs = [(z-1,k*z-2) for k,z in [(1,l),(1,h),(3,L),(3,H)]]
    out = []
    for k,(a,b) in zip((1,3),[clip[:2],clip[2:]]):
        a,b=float(a),float(b)
        zs=[a,b,1.,2./k,(2*r-k)/(k*(r-1))]
        for u,v in hubs:
            aa=k*(r-1)
            bb=-(k+2)*(r-1)-r*u*k+v
            cc=2*(r-1)+2*r*u-v
            disc=bb*bb-4*aa*cc
            if disc >= -1e-13*(1+bb*bb+abs(4*aa*cc)):
                w=-0.5*(bb+copysign(sqrt(max(0.,disc)),bb))
                if w:
                    zs.extend([w/aa, cc/w])
                else:
                    zs.append(-bb/(2*aa))
        out.append(sorted(set(round(min(b,max(a,z)),12)
                              for z in zs if a-1e-10<=z<=b+1e-10)))
    return out

def enrich(D,clip):
    out=[]
    for i,(a,b) in enumerate((clip[:2],clip[2:])):
        zs=set(D[i])
        zs.update(float(a+(b-a)*j/12) for j in range(1,12))
        for x,y in zip(D[i],D[i][1:]):
            if y-x>1e-7:
                zs.add(float(F((x+y)/2).limit_denominator(100000)))
        zs.update(float(F(x).limit_denominator(100000)) for x in D[1-i]
                  if float(a)+1e-6<x<float(b)-1e-6)
        out.append(sorted(set(round(x,12) for x in zs)))
    return out

def model(D,r):
    X=np.array([(z-1,k*z-2) for k,Z in zip((1,3),D) for z in Z])
    n=len(X); m=len(D[0])
    # All cross cables; consecutive same-rail cables span the entire
    # same-rail load cone, since a long cable can be routed along its chord.
    edges=([(i,i+1) for i in range(n-1) if i!=m-1]+
           [(i,j) for i in range(m) for j in range(m,n)])
    i,j=np.array(edges).T
    e=n+np.arange(len(i)); ii=np.arange(n)
    d=X[i]-X[j]
    rows=np.r_[2*ii,2*ii+1,np.full(n,2*n),2*i,2*i+1,2*j,2*j+1]
    cols=np.r_[ii,ii,ii,e,e,e,e]
    val=np.r_[-X[:,0],-r*X[:,1],np.ones(n),d[:,0],d[:,1],-d[:,0],-d[:,1]]
    M=coo_matrix((val,(rows,cols)),shape=(2*n+1,n+len(i))).tocsc()
    return X,M,np.r_[np.zeros(2*n),1.],np.r_[X[:,0]**2,np.zeros(len(i))]

def solve(model,sg):
    X,M,b,c=model
    res=linprog(sg*c,A_eq=M,b_eq=b,bounds=(0,None),method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,
                         "dual_feasibility_tolerance":1e-9})
    if res.status==2:
        return None
    if not res.success:
        return "unknown"
    return sg*res.fun

rng=Random(302617)
rates=list(map(F,["9/8","5/4","3/2","7/4","2","5/2","3","4","6","9","16","32","80"]))
t0=monotonic()
stats=Counter(); hits=[]; difficult=[]; exact_examples=[]
for trial in range(2400):
    if monotonic()-t0>245 or len(hits)>=5:
        break
    l=rng.randrange(1,43); h=rng.randrange(max(l+1,25),86)
    L=rng.randrange(1,25); H=rng.randrange(max(L+1,17),44)
    E=tuple(F(z,24) for z in (l,h,L,H)); r=rng.choice(rates)
    if not (1/E[0]+1/E[2]>2>1/E[1]+1/E[3]):
        continue
    stats["origin interior"]+=1
    Z=outer(E,r)
    if Z is None:
        stats["face excluded exactly"]+=1
        continue
    clip,ab=Z
    cert=[certify(clip,r,x) for x in ab]
    stats["both endpoints certified exactly"]+=int(all(cert))
    stats["individual endpoints certified exactly"]+=sum(cert)
    if all(cert):
        if 0<ab[0]<ab[1]<F(1,3) and len(exact_examples)<4:
            exact_examples.append((tuple(map(str,E)),str(r),tuple(map(str,ab))))
        continue
    D=knots(E,clip,float(r))
    md=model(D,float(r)); me=model(enrich(D,clip),float(r))
    for j,sg in enumerate((1,-1)):
        if cert[j]:
            continue
        vd,ve=solve(md,sg),solve(me,sg)
        if "unknown" in (vd,ve):
            stats["numerically unresolved"]+=1
            continue
        if vd is None and ve is None:
            stats["both sampled sets infeasible"]+=1
            continue
        if ve is None:
            stats["inconsistent numerical infeasibility"]+=1
            continue
        gap=float("inf") if vd is None else sg*(vd-ve)
        case=(tuple(map(str,E)),str(r),("min","max")[j],str(ab[j]),vd,ve)
        if gap>1e-8:
            hits.append(case)
        else:
            stats["matched sampled endpoint"]+=1
            if abs(ve-float(ab[j]))>1e-5:
                difficult.append((abs(ve-float(ab[j])),case))
print("counts",dict(stats))
print("exact non-axis intervals (E,r,[Amin,Amax])",exact_examples)
print("candidate strict extensions, NOT yet certified",hits)
print("largest kinetic shifts for exact followup",
      [v for _,v in sorted(difficult,key=lambda v:-v[0])[:6]])
```
