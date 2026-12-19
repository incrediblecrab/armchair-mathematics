```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

# Minimal passing signed support. Use genuinely chiral singleton columns:
# +H on necklace 11, -H on 13, zero on other nonconstant words.
def rot(w,k):
    return ((w<<k)|(w>>(7-k))) & 127
def rev(w):
    return sum(((w>>i)&1)<<(-i%7) for i in range(7))
def neck(w):
    return min(rot(w,k) for k in range(7))
def br(w):
    return min(neck(w),neck(rev(w)))
supp={0,1,3,5,7,9,11,15,19,21,27,43,127}
words=[w for w in range(128) if br(w) in supp]
V=np.array([[(w>>i)&1 for i in range(7)] for w in words],dtype=np.int64)
A=np.vstack((V.T,np.ones(len(V),dtype=np.int64)))
h=np.array([1 if w in (0,127) or neck(w)==11 else -1 if neck(w)==13 else 0
            for w in words],dtype=np.int64)
# For strict horizontal membership, positive weight on the interior point
# (1/2,...,1/2) is a certificate. In the cube, any supporting hyperplane
# through this point and both constants would also contain all e_i here.
Aint=np.column_stack((A,[1]*7+[2]))
hint=np.array([0]*len(words)+[1],dtype=np.int64)

def ratvec(z):
    q=[Fraction(float(x)).limit_denominator(10000) for x in z]
    d=lcm(*(x.denominator for x in q))
    return np.array([int(x*d) for x in q],dtype=np.int64),d

def optimum(B,c,target):
    sol=linprog(-c,A_eq=B,b_eq=target,bounds=(0,None),method="highs")
    assert sol.success
    v,d=ratvec(sol.x)
    u,k=ratvec(-sol.eqlin.marginals)
    assert (v>=0).all() and (B@v==d*target).all()
    assert (u@B>=k*c).all()
    val=Fraction(int(c@v),d)
    assert val==Fraction(int(u@target),k)
    return val

# Floating hull only proposes valid exclusions. Every accepted x gets
# an exact primal membership certificate (strict when appropriate).
fac=set()
for eq in np.unique(np.round(ConvexHull(V).equations,10),axis=0):
    a,d=ratvec(eq/max(abs(eq[:-1])))
    ev=V@a[:-1]+a[-1]
    assert ev.max()==0 and ev.min()<0
    fac.add(tuple(a))
F=np.array(sorted(fac))
@lru_cache(None)
def roof(x,m):
    return optimum(A,h,np.array(x+(m,),dtype=np.int64))
def distribution(m,strict):
    if m==0: return Counter() if strict else Counter({Fraction(0):1})
    hist=Counter()
    for x in product(range(int(strict),m+1-int(strict)),repeat=7):
        orb={x[k:]+x[:k] for k in range(7)}
        if x!=min(orb): continue
        target=np.array(x+(m,),dtype=np.int64)
        if (F@target).max()>-int(strict): continue
        if strict:
            assert optimum(Aint,hint,target)>0
        hist[roof(x,m)]+=len(orb)
    return hist

C=[distribution(m,False) for m in range(4)]
I=[distribution(m,True) for m in range(6)]
print("signed minimal support:",sorted(supp),"horizontal words:",len(words))
print("closed m=0..3 and interior m=0..5 endpoint denominators:",
      sorted({u.denominator for a in C+I for u in a}),flush=True)
def fiber_count(hist,H,strict):
    # Lower endpoint at x equals minus the upper endpoint at rev(x);
    # these have the same aggregate distribution, not necessarily the
    # same value on an individual fiber.
    if strict:
        return sum(n*(2*(-((-H*u.numerator)//u.denominator))-1) for u,n in hist.items())
    return sum(n*(2*((H*u.numerator)//u.denominator)+1) for u,n in hist.items())
def conv(x,y):
    return list(map(int,np.convolve(x,y)))
den=[(-1)**j*comb(9,j) for j in range(10)]
S=[1,11,48,100,108,60,15,1,0]
def rotate_trace(H):
    return conv([1]*7,[1,4*H-1])+[0]
for H in (1,2,3):
    N=[fiber_count(a,H,False) for a in C]
    T=[fiber_count(a,H,True) for a in I]
    D=conv(N,den)[:4]+conv(T,den)[5:0:-1]
    R=rotate_trace(H)
    nums=[(d+6*r+7*s,d+6*r-7*s,2*(d-r)) for d,r,s in zip(D,R,S)]
    assert all(v>=0 and v%14==0 for row in nums for v in row)
    print("H",H,"closed 0..3",N,"interior 0..5",T)
    print("D",D,"sign multiplicities",[b//14 for a,b,c in nums],flush=True)

# Universal second lower bound for all six surviving supports, all H.
# B_H = conv(({0,1-vector} x [-H,H]) union {(e_i,0)}).
# Write k=min_i x_i, u=x-k*1, j=sum u. At dilation m its lattice
# points have j<=m, 0<=k<=m-j, |z|<=H(m-j), min u=0.
# Indeed move min_i(lambda_i) out of every e_i coefficient into the
# 1-vector coefficient: this only increases the available rectangle mass.
# Thus its identity counts are the convolution below. Its h* equals the
# rotation trace of the WHOLE signed-column hull, for every H.
for H in (1,2,3,10):
    comp=[comb(j+6,6)-(comb(j-1,6) if j>=7 else 0) for j in range(10)]
    rect=[(m+1)*(2*H*m+1) for m in range(10)]
    assert conv(conv(comp,rect)[:10],den)[:10]==rotate_trace(H)+[0]
print("h*(B_H)=(1+t+...+t^6)(1+(4H-1)t)=R_H: D_i>=R_i by h* monotonicity.")

# Combine that inclusion with the common 72-word unit double pyramid.
# There are at least 86 distinct supported binary words, with 4H extra
# lattice points above the two constants; hence D_1>=77+4H.
L=[1,65,870,2830,3208,1304,121,1,0]
R=rotate_trace(1)
lb=[max(a,b) for a,b in zip(L,R)]
lb[1]=max(lb[1],77+4)
Smax=[1,15,61,115,115,61,15,1,0]
print("universal lower bound for 14 times either 1D multiplicity, at every H>=1:",
      [d+6*r-7*s for d,r,s in zip(lb,R,Smax)])
```
