```python
from fractions import Fraction as F
import numpy as np
from sympy.polys.rings import ring
from sympy import ZZ

# Normalize the mean of the three good-group totals to 1. First certify
# the unperturbed complete tripartite graph, allowing unequal group totals.
R,s,t = ring("s,t", ZZ)
g = [1-2*s-t, 1+s-t, 1+s+2*t]  # ordered totals, consecutive gaps 3s,3t
h = [4-z for z in g]             # three times the trial vector used below
P = 2*sum(g[i]*g[j] for i,j in [(0,1),(1,2),(2,0)])
T = 6*g[0]*g[1]*g[2]
U = 2*(P.exquo_ground(2))**2
u = 2*sum(g[i]*g[j]*h[i]*h[j] for i,j in [(0,1),(1,2),(2,0)])
v = sum(g[i]*h[i]**2 for i in range(3))
L = u**3-T*v**3
D = (U*v**4-u**4)*v**2
# f = 4 - P + L^2/D. Prove f >= (6-P)/3.
H = 3*L**2-(2*P-6)*D
lead = sorted((m,int(k)) for m,k in H.items() if sum(m)<=2)
print("base certificate: terms of degree <=2:",lead)
assert {m for m,k in lead} == {(2,0),(1,1),(0,2)}
assert min(k for m,k in lead)>0
def base_ok(a):
    # Every monomial of degree d>=3 is bounded by
    # a^(d-2)*(s²+st+t²) on [0,a]^2.
    error = sum(abs(int(k))*a**(sum(m)-2) for m,k in H.items() if sum(m)>2)
    return error < min(k for m,k in lead)

class I:
    def __init__(self,l,h=None):
        self.l=F(l); self.h=F(l if h is None else h)
    def __add__(a,b):
        if not isinstance(b,I): b=I(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return b+(-a)
    def __mul__(a,b):
        if not isinstance(b,I): b=I(b)
        z=[x*y for x in (a.l,a.h) for y in (b.l,b.h)]
        return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,I): b=I(b)
        assert b.l*b.h>0
        return a*I(1/b.h,1/b.l)
    def __pow__(a,k):
        assert k>=0
        b=I(1)
        for _ in range(k): b=b*a
        return b

centers=[0,5,10]
bad=[2,3,7,8,12,13]
missing=[(1,4),(6,9),(11,14)]
A=np.array([[F(int(4 <= (i-j)%15 <= 11)) for j in range(15)] for i in range(15)],dtype=object)
Amax=A.copy()
for i,j in missing:
    Amax[i,j]=Amax[j,i]=F(1)

def verify(q):
    a=F(1,q)
    # All six shoulders and six bad cells <=a. Each good-group total in
    # [1-a,1+a]. No equality or periodicity constraints on individual cells.
    W=[I(1-3*a,1+a) if i in centers else I(0,a) for i in range(15)]
    H=[I(F(1,2)) if i in bad else I(1-a/3,1+a/3) for i in range(15)]
    def endpoint(which,M):
        w=np.array([getattr(z,which) for z in W],dtype=object)
        h=np.array([getattr(z,which) for z in H],dtype=object)
        Q=M*w
        Q2=Q@Q
        Q3=Q2@Q
        return (Q2.trace(),Q3.trace(),(Q2@Q2).trace(),(w*h)@(Q@h),
                w@(h*h),M@w,Q@M,Q2@M,Q3@M,Q@h)
    low=endpoint("l",A); high=endpoint("h",Amax)
    def box(k,*idx):
        if idx: return I(low[k][idx],high[k][idx])
        return I(low[k],high[k])
    N=I(3,3+6*a)
    p,t3,t4,u,v=[box(k) for k in range(5)]
    r=u/v
    ell=r**3-t3
    d=t4-r**4
    if min(ell.l,d.l)<=0: return None
    b=ell/d
    fR=6*r**2*b+4*r**3*b**2
    fT=-2*b
    fU=-(b**2)
    # For insertion of a bad-cell weight z, bound df/dz along the
    # insertion path. Here f=4N²/9-P+(r³-T)²/(U-r⁴).
    add=[]
    for i in bad:
        dr=(2*H[i]*box(9,i)-r*H[i]**2)/v
        add.append(N*F(8,9)-2*box(5,i)+fR*dr+
                   3*fT*box(7,i,i)+4*fU*box(8,i,i))
    # For deletion of one good-good biclique, interpolate linearly between
    # the endpoint tuples (P,T,U,r), not between their adjacency matrices.
    # The following are the exact endpoint changes divided by M=w_i*w_j.
    rem=[]
    for i,j in missing:
        dr=-2*H[i]*H[j]/v
        dt=-6*box(6,i,j)
        du=-8*box(7,i,j)+4*(W[i]*box(5,i)+W[j]*box(5,j))-2*W[i]*W[j]
        rem.append(2+fR*dr+fT*dt+fU*du)
    def floors(vs): return min(x.l*1000000//1 for x in vs)
    return base_ok(a),floors(add),floors(rem)

for q in (10**4,10**5,10**6,10**7):
    print("radius 1/%d; base pass, lower bounds x10^6 for bad insertion and biclique deletion:"%q,verify(q))
```
