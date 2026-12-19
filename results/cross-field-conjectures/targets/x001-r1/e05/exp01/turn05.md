```python
from itertools import permutations, product
from fractions import Fraction as F
from collections import Counter
from math import isqrt
from hashlib import sha256
from time import monotonic
import numpy as np
from scipy.optimize import linprog

tail = list(product((-1, 1), repeat=2))
def canon(v):
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def orbit(h):
    return {canon((h[0], y*h[1], *(h[2+tail.index((i*y, j*z))] for i,j in tail)))
            for y,z in tail}

raw = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(permutations(map(int, typ))):
        ix = [i for i in range(6) if v[i]]
        for signs in product((-1,1), repeat=len(ix)-1):
            h = list(v)
            for i,z in zip(ix[1:], signs):
                h[i] *= z
            raw.add(tuple(h))
R = sorted({min(orbit(h)) for h in raw})
S = sorted({min(orbit((1,)+s)) for s in product((-1,1), repeat=5)})
S8 = [S[i] for i in (0,1,2,3,6,7,8,9)]
A4 = np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orbit(t))//len(orbit(t))
                for t in S8] for h in R], dtype=np.int64)
H = np.array(R, dtype=np.int64)
I,J = H[:,:2].T
P,Q,T = (H[:,2:].sum(axis=1), H[:,2:] @ np.array([i for i,j in tail]),
         H[:,2:] @ np.array([j for i,j in tail]))
q2 = np.array([2,1,0,1,1,0,1,2],dtype=np.int64)
special = []
for k,h in enumerate(R):
    if abs(I[k])==abs(J[k])==1 and not any(h[2:]):
        assert np.all(A4[k]==4)
    elif not I[k] and not J[k] and sum(map(bool,h[2:4]))==sum(map(bool,h[4:]))==1 and max(map(abs,h))==1:
        assert np.array_equal(A4[k],4*(q2 if P[k] else 2-q2))
    elif not I[k] and not J[k] and all(abs(x)==1 for x in h[2:]) and max(abs(P[k]),abs(Q[k]))==4:
        assert np.array_equal(A4[k],8*(q2 if P[k] else 2-q2))
    else:
        continue
    special.append(k)
other = [i for i in range(len(R)) if i not in special]
assert (len(raw),len(R),len(S),len(special))==(3254,848,10,7)
A4 = A4[other]
I,J,P,Q,T = [x[other] for x in (I,J,P,Q,T)]

# For a sign-orbit mass vector m/den supported on S8, q=q2.m/(2den).
# Non-axis special expectations are 2q,2(1-q),4q,4(1-q).
# Put A=sqrt(1-c^2), B=sqrt(1-d3^2), C=c*d3 and X0=cos(alpha)cos(rho),
# Y0=sin(alpha)sin(rho). Since C^2 <= t^2(1-A^2 B^2)/(2-t^2),
# if X0^2,Y0^2 >= t^2/(2-t^2) then
# sqrt((AB X0)^2+C^2)<=X0, and similarly for Y0.
# Thus every special ray is covered by ANY q in [X0,1-Y0], nonempty by Cauchy.
D,den = 100000,10000000
def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)
def cs(p): return (1-p*p)/(1+p*p),2*p/(1+p*p)
def quantize(weights):
    w = np.maximum(0,weights)
    w *= den/w.sum()
    m = np.floor(w).astype(np.int64)
    m[np.argsort(-(w-m))[:den-int(m.sum())]] += 1
    assert min(m)>=0 and m.sum()==den
    return m

# Find two masses feasible on all ordinary rays throughout a cell. One has
# q<=1-max(Y0), the other q>=max(X0). Their segment therefore intersects
# [X0,1-Y0] at every point. Only exact inequalities can accept a cell.
aub = []
for sign in (1,-1):
    aub.append(np.column_stack((np.vstack((-A4/4,sign*q2/2)),np.ones(len(A4)+1))))
eq = np.array([[1.]*8+[0.]])
def find(bup, lim, direction):
    sign=(1,-1)[direction]
    rhs=np.r_[-bup/D,sign*lim/D]
    r=linprog([0]*8+[-1],A_ub=aub[direction],b_ub=rhs,A_eq=eq,b_eq=[1.],
              bounds=[(0,None)]*8+[(None,None)],method="highs-ds")
    if not r.success:
        raise ArithmeticError(r.message)
    if r.x[-1] < -1e-8:
        return None
    m=quantize(r.x[:8])
    if sign*(int(q2@m)*D-2*den*lim)>0 or np.any((A4@m)*D < 4*den*bup):
        return None
    return tuple(map(int,m))

def certify(box,t):
    p0,p1,r0,r1=box
    au,bl=cs(p0); al,bu=cs(p1)
    xu,yl=cs(r0); xl,yu=cs(r1)
    if min(al*xl,bl*yl)**2*(2-t*t)<t*t:
        return None
    # Outward interval arithmetic for ordinary rays. Use int64 only with
    # the explicit bounds below. Retain the correlation cos^2(rho)+sin^2(rho)=1.
    amin,amax=floor(D*(1-t*t)*al),ceil(D*au)
    bmin,bmax=floor(D*(1-t*t)*bl),ceil(D*bu)
    ia=np.maximum(abs(D*I+amin*P),abs(D*I+amax*P))**2
    jb=np.maximum(abs(D*J+bmin*Q),abs(D*J+bmax*Q))**2
    w0,w1=floor(D*xl*xl),ceil(D*xu*xu)
    tc=ceil(D*t*t)*T
    assert D*(int(ia.max())+int(jb.max())+int(abs(tc).max())**2)<2**63
    n3=np.maximum(w0*ia+(D-w0)*jb,w1*ia+(D-w1)*jb)+D*tc**2
    bup=np.fromiter((1+isqrt((int(z)-1)//D) if z else 0 for z in n3),dtype=np.int64)
    assert np.all(D*bup**2>=n3)
    L=floor(D*(1-bu*yu)); U=ceil(D*au*xu)
    m0=find(bup,L,0)
    if m0 is None:
        return None
    if sum(int(z)*m for z,m in zip(q2,m0))*D>=2*den*U:
        return m0,m0
    m1=find(bup,U,1)
    return None if m1 is None else (m0,m1)

root=(F(1,4),F(1,2),F(1,4),F(1,2))
start=monotonic()
for t,maxtime in ((F(1,32),115),(F(1,8),235)):
    queue=[(0,root)]
    good=Counter()
    bad=Counter()
    unresolved=[]
    digest=sha256()
    least=None
    while queue and monotonic()-start<maxtime:
        depth,box=queue.pop()
        cert=certify(box,t)
        if cert is not None:
            good[depth]+=1
            record=repr((tuple(map(str,box)),cert))
            digest.update((record+"\n").encode())
            if least is None or depth<least[0]:
                least=(depth,record)
            continue
        if depth==7:
            bad[depth]+=1
            if len(unresolved)<2:
                unresolved.append(tuple(map(str,box)))
            continue
        p,P1,r,R1=box
        pm,rm=(p+P1)/2,(r+R1)/2
        queue.extend((depth+1,(a,b,c,d)) for a,b in ((p,pm),(pm,P1)) for c,d in ((r,rm),(rm,R1)))
    for depth,box in queue:
        bad[depth]+=1
    area=sum((F(n,4**i) for i,n in good.items()),F(0))
    assert area+sum((F(n,4**i) for i,n in bad.items()),F(0))==1
    print("t",t,"certified fraction of the full independent p,r square",area,
          "accepted depths",dict(sorted(good.items())),"unresolved depths",dict(sorted(bad.items())),
          "queue",len(queue),"elapsed",round(monotonic()-start,1),
          "cover digest",digest.hexdigest(),"sample certificate",least,"unresolved samples",unresolved,flush=True)
```
