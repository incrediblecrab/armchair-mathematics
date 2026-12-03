```python
from fractions import Fraction as Fr
from itertools import combinations

# Certify a box of independently varying weights around a strict cut survivor.
# Each value is c + d.y + error, |y_i|<=1, |error|<=e. All bounds are rational.
class Taylor:
    def __init__(self, c, d=(0,)*15, e=0):
        self.c, self.d, self.e = c, d, e
        self.rad = sum(map(abs,d)) + e
    def __add__(a,b):
        if not isinstance(b,Taylor):
            return Taylor(a.c+b,a.d,a.e)
        return Taylor(a.c+b.c,tuple(x+y for x,y in zip(a.d,b.d)),a.e+b.e)
    __radd__=__add__
    def __neg__(a):
        return Taylor(-a.c,tuple(-x for x in a.d),a.e)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,Taylor):
            return Taylor(a.c*b,tuple(x*b for x in a.d),a.e*abs(b))
        return Taylor(a.c*b.c,tuple(a.c*y+b.c*x for x,y in zip(a.d,b.d)),
                      abs(a.c)*b.e+abs(b.c)*a.e+a.rad*b.rad)
    __rmul__=__mul__
    def __pow__(a,k):
        assert k>=0
        if k==0: return Taylor(1)
        if k==1: return a
        z=a**(k//2)
        return z*z if k%2==0 else z*z*a
    def lo(a): return a.c-a.rad
    def hi(a): return a.c+a.rad

A=[[int(4<=(i-j)%15<=11) for j in range(15)] for i in range(15)]
assert all(A[i][j] for i,j in combinations((0,5,10),2))
assert not any(all(A[i][j] for i,j in combinations(T,2)) for T in combinations(range(15),4))
center=[6000,1000,5,5,1000]*3

def q(w,h):
    wh=[a*b for a,b in zip(w,h)]
    return [sum(x for x,b in zip(wh,row) if b) for row in A]

degree=q(center,[1]*15)
shift=[3*a+sum(center)*b for a,b in zip(q(center,degree),degree)]
h=[round(Fr(100*x,max(shift))) for x in shift]
print("Fixed integer Rayleigh trial vector:",h)

def verify(k):
    # All shoulders have independent radius k, centers radius 6k,
    # and all six intervening cells independently range from 0 to 10.
    radii=[6*k,k,5,5,k]*3
    w=[Taylor(x,tuple(r if j==i else 0 for j in range(15)))
       for i,(x,r) in enumerate(zip(center,radii))]
    n=sum(w)
    inc=[a*b for a,b in zip(w,q(w,[1]*15))]
    p=sum(inc)
    T=U=0
    for i in range(15):
        for j in range(i,15):
            c=sum(w[l] for l in range(15) if A[i][l] and A[j][l])
            pair=(1 if i==j else 2)*w[i]*w[j]
            if A[i][j]: T+=pair*c
            U+=pair*(c*c)
    u=sum(a*b*c for a,b,c in zip(w,h,q(w,h)))
    v=sum(a*b*b for a,b in zip(w,h))
    r0=Fr(u.c,v.c)
    beta=(r0**3-T.c)/(U.c-r0**4)
    assert beta>0 and v.lo()>0
    # Lower-bound (L^2/D) by 2 beta (r^3-T) - beta^2 (U-r^4),
    # then take the tangent in r at r0 to the two positive convex powers.
    J=(Fr(4,9)*n**2-p-2*beta*T-beta**2*U-4*beta*r0**3-3*beta**2*r0**4)*v \
        +(6*beta*r0**2+4*beta**2*r0**3)*u
    deficit=Fr(2,3)*n**2-p
    stronger=J-Fr(1,3)*deficit*v
    cut=[]
    for i in range(15):
        e=sum(inc[(i+j)%15] for j in range(3))
        cut.append(4*n**2*(4*n**2-6*p-6*e)+81*e**2)
    fmax=max(z.hi() for z in cut)
    ok=fmax<0 and J.lo()>0
    if ok:
        assert (9*p-4*n**2).lo()>0
    print("k",k,"all cuts rigorously fail:",fmax<0,"moment rigorously passes:",J.lo()>0,
          "margin >= deficit/3 certified:",stronger.lo()>=0,
          "max F upper bound:",fmax,
          "certified floor(10^6 * Delta/N^2) lower bound:",
          int(10**6*J.lo()//(v.hi()*n.hi()**2)) if J.lo()>0 else None)
    if k==1: print("r0, beta:",r0,beta)
    return ok

for k in (1,2,5,10,15,20,25,30,40,50,75):
    verify(k)
```
