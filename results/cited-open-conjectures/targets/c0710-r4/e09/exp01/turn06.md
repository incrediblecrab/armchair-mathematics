```python
from math import prod
from fractions import Fraction as F
from sympy import primerange

p = 11
bad = (2,3,5,7,13)
rows = [(120,40,10,28,16,(F(3,2),F(3,4),F(1,2),0,0)),
        (156,52,13,40,16,(F(3,2),F(5,6),0,0,F(1,2))),
        (520,130,78,90,12,(F(3,2),0,F(1,2),0,F(1,2)))]

# Certify that the constant point P0=(130,520) on the last rank-one
# factor spans its free part modulo 11. At a good auxiliary prime l,
# [#E(F_l)/11]P0 != O proves that P0 is not 11-divisible.
def add(P,Q,l,B,H):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and (y+w)%l==0: return None
    s=((3*x*x-2*(B+H)*x+B*H)*pow(2*y,-1,l) if P==Q
       else (w-y)*pow(z-x,-1,l))%l
    t=(s*s+B+H-x-z)%l
    return (t,(s*(x-t)-y)%l)
def mul(n,P,l,B,H):
    T=None
    while n:
        if n&1: T=add(T,P,l,B,H)
        P=add(P,P,l,B,H); n//=2
    return T
def order(l,B,H):
    sq={y*y%l for y in range(l)}
    return 1+sum(1 if v==0 else 2*int(v in sq)
                 for x in range(l) for v in [x*(x-B)*(x-H)%l])
print("E4 torsion control at 19: order",order(19,78,90))
for l in primerange(17,3000):
    n=order(l,78,90)
    if n%11: continue
    P0=(130%l,520%l)
    W=mul(n//11,P0,l,78,90)
    if W is not None:
        print("E4 nondivisibility certificate: l,order,P0,[order/11]P0,[11]W",
              l,n,P0,W,mul(11,W,l,78,90))
        break
else:
    raise ArithmeticError("no nondivisibility witness")

def two(x,z,B,H):
    return (x*x-B*H*z*z)**2,4*x*z*(x-B*z)*(x-H*z)
def three(x,z,B,H):
    a,b=-(B+H),B*H
    d=3*x**4+4*a*x**3*z+6*b*x*x*z*z-b*b*z**4
    v=x**6+2*a*x**5*z+5*b*x**4*z*z-5*b*b*x*x*z**4-2*a*b*b*x*z**5-b**3*z**6
    return x*d*d-8*x*(x-B*z)*(x-H*z)*v,z*d*d
def rho(c):
    c=F(c)
    return c.numerator*pow(c.denominator,-1,p)%p
def flog(x):
    return (pow(x,p-1,p*p)-1)//p*pow(p-1,-1,p)%p
def LW(row,t):
    K,C,B,H,m,_=row
    n=p**3
    x,z=(C+K*t)%n,1
    for f in ([two]*4 if m==16 else [two,two,three]):
        x,z=f(x,z,B,H); x%=n; z%=n
    assert x%p and z%(p*p)==0
    return flog(x)*pow(m*m,-1,p)%p, (z//(p*p))*pow(x*m*m,-1,p)%p
base=[LW(row,0) for row in rows]
hg=[(L-sum(rho(c)*flog(l) for c,l in zip(row[-1],bad)))%p
    for (L,_),row in zip(base,rows)]

# The homogeneous coordinates are integral polynomials in t. Under either
# substitution below, terms of degree >=3 in u vanish modulo p^3.
# L modulo p is affine, W modulo p is at most quadratic. Interpolate
# the *polynomial*, then check all its values independently.
def coeffs(v):
    c=v[0]
    return (c,(v[1]-v[-1])*pow(2,-1,p)%p,
            ((v[1]+v[-1])*pow(2,-1,p)-c)%p)
for disk in ("constant","branch10"):
    V=[[] for _ in range(3)]; T=[[] for _ in range(3)]; D=[]
    for u in range(p):
        t=p*u if disk=="constant" else (p*p*u*u-1)*pow(10,-1,p**3)%p**3
        lw=[LW(row,t) for row in rows]
        for j,(L,W) in enumerate(lw):
            V[j].append(L); T[j].append(W)
        eq=[(lw[j][0]-base[j][0]-hg[j]*(lw[j][1]*pow(base[j][1],-1,p)-1))%p
            for j in (0,1)]
        D.append((eq[1]-eq[0])%p)
    for label,v in [("L"+str(i),v) for i,v in enumerate(V)]+[
            ("W"+str(i),v) for i,v in enumerate(T)]+[("QC difference",D)]:
        c,b,a=coeffs(v)
        assert v==[(c+b*u+a*u*u)%p for u in range(p)]
        print(disk,label,"coefficients (1,u,u²)",(c,b,a))
    print(disk,"digits meeting QC difference = W2 = 0:",
          [u for u in range(p) if D[u]==T[2][u]==0])
```
