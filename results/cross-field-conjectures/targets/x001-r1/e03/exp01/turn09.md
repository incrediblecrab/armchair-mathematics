```python
import itertools as it
import math
import random
import time
from collections import Counter
from fractions import Fraction as F

import numpy as np

# Resolve the earlier uncertified samples. Certify the EXACT optimum, not just
# a high-precision estimate: round the two candidate CHSH costs DOWN and every
# competing cost UP. If that pair still wins, lift its exact dual distribution.
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=object)
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1),repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(v for v in h if v)>0:
                rays.add(h)
rays = sorted(rays)
R = np.array(rays,dtype=object)
A = abs(S@R.T)
pairs = list(it.combinations(range(5),2))
P = [(rays.index(tuple(int(i==a)+int(i==b) for i in range(5))),
      rays.index(tuple(int(i==a)-int(i==b) for i in range(5)))) for a,b in pairs]
L = abs(R).sum(axis=1)
assert A.shape==(16,140)
start = np.c_[A,np.eye(16,dtype=int),np.ones(16,dtype=int)]
stats = Counter()
details = []
began = time.monotonic()

def simplex(c):
    T=np.vstack([start,np.array([*(-c),*([0]*17)],dtype=object)])
    basis=list(range(140,156))
    den=1
    seen=set()
    bland=False
    for step in range(2000):
        neg=np.flatnonzero(T[-1,:-1]<0)
        if not len(neg):
            x=np.zeros(140,dtype=object)
            for i,j in enumerate(basis):
                if j<140: x[j]=T[i,-1]
            y=T[-1,140:156]
            value=T[-1,-1]
            assert min(x)>=0 and max(A@x)<=den and min(y)>=0
            assert min(y@A-den*c)>=0 and c@x==value==sum(y)
            return F(value,den),x,den
        key=tuple(sorted(basis))
        bland |= key in seen
        seen.add(key)
        j=neg[0] if bland else min(neg,key=lambda k:T[-1,k])
        rows=np.flatnonzero(T[:-1,j]>0)
        i=rows[0]
        for k in rows[1:]:
            a,b=T[k,-1]*T[i,j],T[i,-1]*T[k,j]
            if a<b or (a==b and basis[k]<basis[i]): i=k
        new=T[i,j]
        row=T[i].copy()
        T=(new*T-T[:,j,None]*row)//den
        T[i]=row
        basis[i]=j
        den=new
    raise ArithmeticError("pivot limit")

def chopped(n,d,J):
    return (1 if n>=0 else -1)*math.isqrt(n*n*J*J//d)

def classify(dirs,t,bits):
    # dirs are exact integer homogeneous coordinates, normalized to unit length.
    p,q=t.numerator,t.denominator
    K=1<<bits
    J=K<<12
    C=[]
    for x,y in dirs:
        d=(p*p+q*q)*(x*x+y*y)
        C.append((chopped(q*x,d,J),chopped(p*y,d,J)))
    C=np.array(C,dtype=object)
    xs,ys=(R@C).T
    r=np.array([math.isqrt(x*x+y*y) for x,y in zip(xs,ys)],dtype=object)
    lo=np.maximum(0,(r-2*L)//(J//K))
    hi=(r+1+2*L+(J//K)-1)//(J//K)
    assert max(hi-lo)<=3
    contacts=[k for k,(i,j) in enumerate(pairs)
              if p*p*dirs[i][0]*dirs[j][0]+q*q*dirs[i][1]*dirs[j][1]==0]
    best=max(lo[i]+lo[j] for i,j in P)
    possible=[k for k,(i,j) in enumerate(P) if hi[i]+hi[j]>=best]
    if len(contacts)<=1:
        for k in contacts or possible:
            plus,minus=P[k]
            cost=hi.copy()
            cost[[plus,minus]]=lo[[plus,minus]]
            value,_,_=simplex(cost)
            if 2*value==lo[plus]+lo[minus]:
                # Every feasible dual attaining this mass assigns total masses
                # lo_plus/(2K), lo_minus/(2K) to the two parity classes. Increase
                # each to the exact radical mass. This only helps all other rays.
                return ("exact CHSH optimum "+("= 1" if contacts else "< 1"),contacts)
    if contacts:
        # Simultaneous tight pairs: reserve uniform mass; prescribe moments
        # accurate to 2/K and restore them by orthogonal Walsh corrections.
        reserve=128
        cost=hi+6*(reserve+2*len(contacts))+1
        for k in contacts:
            i,j=pairs[k]
            gh=round(F(K*K*(C[i]@C[j]),J*J*(K-reserve)))
            plus,minus=P[k]
            cost[plus],cost[minus]=K+gh,K-gh
        value,_,_=simplex(cost)
        if value==K:
            assert reserve>2*len(contacts)
            return ("exact CHSH optimum = 1",contacts)
    value,x,den=simplex(hi)
    lower=F(lo@x,den*K)
    if lower>1:
        print("PROJECTED VIOLATION",dirs,t,[(rays[i],str(F(x[i],den))) for i in np.flatnonzero(x)],
              "strict lower bound",lower,flush=True)
        return ("needs Frobenius certificate",contacts)
    if value<K:
        return ("strictly below 1; maximizer unresolved",contacts)
    return ("unresolved",contacts)

def test(dirs,t,kind,bits=240):
    outcome,c=classify(dirs,t,bits)
    if outcome=="unresolved":
        outcome,c=classify(dirs,t,2*bits)
    stats[kind,outcome]+=1
    if c or outcome in ("unresolved","needs Frobenius certificate"):
        details.append((kind,str(t),dirs,outcome,[pairs[k] for k in c]))

def ratangle(x):
    x=(x+math.pi/2)%math.pi-math.pi/2
    n,d=F(round(math.tan(x/2)*2**22),2**22).as_integer_ratio()
    return (d*d-n*n,2*d*n)

rng=np.random.default_rng(202612046)
for t in map(F,["1","19/20","3/4","5/12","1/4","1/8","1/32","1/128","1/1024"]):
    t0=float(t)
    for j in range(60):
        a,c,f=rng.uniform(-np.pi/2,np.pi/2,3)
        if j%2:
            a,c=np.arctan(t0**rng.uniform(0,2,2)*np.tan([a,c]))
        partner=lambda x: math.atan2(t0*t0*math.cos(x),-math.sin(x))
        ang=np.array([a,partner(a),c,partner(c),f])
        pert=ang+rng.normal(size=5)*10**rng.uniform(-4,-.3)
        free=rng.uniform(-np.pi/2,np.pi/2,5)
        if j%2:
            free=np.arctan(t0**rng.uniform(0,2,5)*np.tan(free))
        test([ratangle(x) for x in pert],t,"turn 6 perturbed")
        test([ratangle(x) for x in free],t,"turn 6 unrestricted")
    print("finished",str(t),"exact counts",dict(stats),flush=True)
    if time.monotonic()-began>200:
        print("first sweep time budget",flush=True)
        break

# Rebuild the unrestricted turn-7 tuples, inspecting all exact pair contacts.
# A coincidental CHSH contact alone explains a lower bound, not an upper bound;
# the same integer LP above independently verifies the upper bound.
rr=random.Random(2611246047)
def signed():
    return rr.choice((-1,1))*F(rr.randint(1,11),rr.randint(1,11))
for t in [F(3,4),F(1,8),F(1,1<<12),F(1,1<<32),F(1,1<<64),1-F(1,1<<32)]:
    for j in range(18):
        d=F(1,1<<[8,24,48][j%3])
        m0=signed()*t**rr.choice((-1,0,1,2,3))
        m1=-t*t/m0
        m2=rr.choice((m0,m1))*(1+d) if j%3!=1 else signed()*t**rr.choice((-1,0,1,2,3))
        if m2 in (m0,m1): m2*=1+d
        m3=-t*t/m2
        m4=rr.choice((m0,m1,m2,m3))*(1-d) if j%2 else signed()*t**rr.choice((0,1,2))
        m=[signed()*t**rr.choice((-1,0,1,2,3)) for _ in range(5)]
        if any(m[i]*m[k]==-t*t for i,k in pairs):
            test([(x.denominator,x.numerator) for x in m],t,"turn 7 incidental contact",640)
print("final classifications",dict(stats))
for row in details:
    print("non-strict or unresolved sample:",row)
```
