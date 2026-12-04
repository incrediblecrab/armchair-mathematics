```python
from itertools import product
from math import gcd
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import Matrix, integer_nthroot

def cap(m):
    return int(integer_nthroot(108*m//19, 3)[0])

def rho(x,m):
    r = x % m
    return np.minimum(r,m-r)

def canonical(m,a,b):
    v = (1,a,b)
    return (m,*min(tuple(sorted(min(x*pow(u,-1,m)%m,-x*pow(u,-1,m)%m)
                                for j,x in enumerate(v) if j!=i))
                   for i,u in enumerate(v) if gcd(u,m)==1))

def equality_seeds(m):
    D,E = cap(m),cap(m*m)
    h = m//2
    cut = (3*m+E-1)//E
    pos = np.arange(m,dtype=np.int64)
    y = np.arange(1,D+1)
    j = np.arange(1,min(h,E)+1)
    for a in range(h+1):
        p = min(m,int((y+rho(a*y,m)).min()))
        if p<cut:
            continue
        T = np.minimum(D+1,rho(pos,m))
        np.minimum.at(T,a*y%m,y)
        np.minimum.at(T,-a*y%m,y)
        T = np.minimum(np.minimum.accumulate(T-pos)+pos,
                       np.minimum.accumulate((T+pos)[::-1])[::-1]-pos)
        b = np.arange(a,h+1)
        d = np.minimum(p,1+T[b])
        for z in range(2,D+1):
            keep = d>=cut
            b,d = b[keep],d[keep]
            if not len(b):
                break
            d = np.minimum(d,z+T[z*b%m])
        if len(b):
            e = np.minimum(m,(j+rho(a*j,m)+rho(b[:,None]*j,m)).min(axis=1))
            for i in np.flatnonzero(d*e==3*m):
                yield canonical(m,a,int(b[i]))

def cof(B):
    return np.cross(B[...,[1,2,0],:],B[...,[2,0,1],:])

def norm(v):
    return np.abs(v).sum(axis=-1)

def primitive(h):
    return (c for c in product(*(range(-int(x),int(x)+1) for x in h))
            if c>(0,0,0) and gcd(*c)==1)

def contacts(B,C,m,upper):
    # For ||cB||_1 <= upper, bound each coefficient using B^{-1}.
    h = upper*np.abs(C).max(axis=1)//m
    choices = [(int(norm(c@B)),c) for c in primitive(h)]
    d = min(q for q,c in choices)
    return d,[c for q,c in choices if q==d],tuple(map(int,h))

def bez(a,b):
    if b==0:
        return abs(a), (1 if a>=0 else -1), 0
    g,s,t = bez(b,a%b)
    return g,t,s-a//b*t

def verify_integer(t,B,C0,P,C1,C2,shortB,shortC,seed):
    A = t*B+P
    H = t*t*C0+t*C1+C2
    m = np.abs((A[:,0,:]*H[:,0,:]).sum(axis=1))
    u,w = norm(A).min(axis=1),norm(H).min(axis=1)
    keep = (m>=2)&(u*w>3*m)&(np.gcd.reduce(np.abs(H),axis=1)==1).any(axis=1)
    A,H,m,u,w = (x[keep] for x in (A,H,m,u,w))
    for c,k in zip(shortB,shortC):
        if not len(m):
            return
        u,w = np.minimum(u,norm(c@A)),np.minimum(w,norm(k@H))
        keep = u*w>3*m
        A,H,m,u,w = (x[keep] for x in (A,H,m,u,w))
    for L,J,M,U,W in zip(A,H,m,u,w):
        M = int(M)
        d,cs,h = contacts(L,J,M,int(U))
        e,ks,g = contacts(J,L,M,int(W))
        if d*e<=3*M:
            continue
        i = next(i for i in range(3) if gcd(*map(int,J[:,i]))==1)
        v = [0]*3
        for row in J.tolist():
            _,s,r = bez(v[i],row[i])
            v = [s*x+r*y for x,y in zip(v,row)]
        assert v[i]==1
        a,b = [v[j]%M for j in range(3) if j!=i]
        print("HIT (m,a,b,d,e)", (M,a,b,d,e), "product", Fraction(d*e,M),
              "seed,t",seed,t,"basis before moving column",i,"to front",L.tolist(),
              "cofactor rows",J.tolist(),"primal coefficient box",h,"minimizers",cs,
              "scaled dual coefficient box",g,"minimizers",ks,flush=True)
        raise SystemExit

mods = [38,190,312,518,635,645,784,1098,1729,1764,2002,2616,2648,
        3302,3354,3591,3627,3681,3708,3780]
seeds = sorted({s for m in mods for s in equality_seeds(m)})
assert len(seeds)==28
Pall = np.array(list(product((-1,0,1),repeat=9)),dtype=np.int64).reshape(-1,3,3)
Pall = Pall[np.any(Pall!=0,axis=(1,2))]
small = list(primitive((2,2,2)))
hist = Counter()
finite_trials = 0
undecided = []

for seed in seeds:
    m0,a,b = seed
    B = np.array(Matrix([[m0,0,0],[-a,1,0],[-b,0,1]]).lll().tolist(),dtype=np.int64)
    if int(B[0]@cof(B)[0])<0:
        B[0] = -B[0]
    C0 = cof(B)
    assert B[0]@C0[0]==m0
    d,cs,_ = contacts(B,C0,m0,int(norm(B).min()))
    e,ks,_ = contacts(C0,B,m0,int(norm(C0).min()))
    assert d*e==3*m0
    shortB = sorted(small,key=lambda c:int(norm(c@B)))
    shortC = sorted(small,key=lambda c:int(norm(c@C0)))
    P = Pall
    C2 = cof(P)
    C1 = cof(B+P)-C0-C2
    m1 = (P*C0).sum(axis=(1,2))
    m2 = (B*C2).sum(axis=(1,2))
    m3 = (P[:,0,:]*C2[:,0,:]).sum(axis=1)

    for T in (1,2,4,8,16,32,64,128,256,512,1024):
        # t=T+s. Bound both norms coefficientwise in s>=0 by triangle
        # inequalities; compare the product with the exact cubic 3 det(tB+P).
        # The leading coefficients already agree because this seed has d*e=3*m0.
        v0 = np.minimum.reduce([norm(T*(c@B)+c@P) for c in cs])
        M0 = ((m0*T+m1)*T+m2)*T+m3
        M1 = (3*m0*T+2*m1)*T+m2
        M2 = 3*m0*T+m1
        certified = np.zeros(len(P),dtype=bool)
        for k in ks:
            q0,q1,q2 = k@C0,k@C1,k@C2
            w0 = norm((T*q0+q1)*T+q2)
            w1 = norm(2*T*q0+q1)
            certified |= ((v0*w0<=3*M0)&(d*w0+v0*w1<=3*M1)&
                          (d*w1+v0*e<=3*M2))
        hist[T] += int(certified.sum())
        keep = ~certified
        P,C1,C2,m1,m2,m3 = (x[keep] for x in (P,C1,C2,m1,m2,m3))
        if not len(P):
            break
        if T==1024:
            undecided.append((seed,len(P)))
            break
        for t in range(T,2*T):
            finite_trials += len(P)
            verify_integer(t,B,C0,P,C1,C2,shortB,shortC,seed)

print("seed count",len(seeds),"nonzero offset matrices per seed",len(Pall),
      "rays",len(seeds)*len(Pall),"certified for every real t >= T by first T",
      dict(sorted(hist.items())),"finite integer ray/scale cases in gaps",finite_trials,
      "unresolved tails starting at 1024",undecided,"cyclic wins",0,flush=True)
```
