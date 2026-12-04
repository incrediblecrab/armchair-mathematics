```python
from fractions import Fraction as F
from functools import lru_cache
from math import prod

# Compute in Z_13<u>/169, not by evaluating at the 13 residues.
# All inputs to division polynomials have the form a+13*b*u mod 169.
p, M = 13, 169

class Aff:
    def __init__(self, a, b=0):
        self.a, self.b = a % M, b % p
    def __add__(x, y):
        y = aff(y)
        return Aff(x.a+y.a, x.b+y.b)
    __radd__ = __add__
    def __neg__(x):
        return Aff(-x.a, -x.b)
    def __sub__(x, y):
        return x + (-aff(y))
    def __rsub__(x, y):
        return aff(y) + (-x)
    def __mul__(x, y):
        y = aff(y)
        return Aff(x.a*y.a, x.a*y.b + x.b*y.a)
    __rmul__ = __mul__
    def inv(x):
        z = pow(x.a, -1, M)
        return Aff(z, -x.b*z*z)
    def __pow__(x, n):
        if n < 0:
            return x.inv()**(-n)
        r = Aff(1)
        while n:
            if n & 1: r = r*x
            x = x*x
            n //= 2
        return r
    def __eq__(x, y):
        y = aff(y)
        return (x.a,x.b) == (y.a,y.b)

def aff(z):
    return z if isinstance(z, Aff) else Aff(z)

def over13(z):
    assert z.a % p == 0
    return (z.a//p, z.b)

def logdigit(z):
    # log(z)/13 mod 13 coefficientwise by the Fermat quotient.
    z = aff(z)
    a,b = over13(z**12-1)
    return (a*pow(12,-1,p)%p, b*pow(12,-1,p)%p)

def scale(k, v):
    return tuple(k*x%p for x in v)

def fs(x):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,p)%p

curves=[((-200,-75,-24),12,{2:F(2),3:F(1,2),5:F(4,3)}),
        ((196,441,900),20,{2:F(3),3:F(3,2),7:F(1)})]

def local(roots,n,x,y):
    A=-sum(roots)
    B=sum(roots[i]*roots[j] for i in range(3) for j in range(i))
    C=-prod(roots)
    b2,b4,b6,b8=4*A,2*B,4*C,4*A*C-B*B
    assert y*y == prod(x-e for e in roots)
    @lru_cache(None)
    def d(k):
        if k==0: return Aff(0)
        if k==1: return Aff(1)
        if k==2: return 2*y
        if k==3: return 3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8
        if k==4:
            return 2*y*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+
                        10*b8*x*x+(b2*b8-b4*b6)*x+b4*b8-b6*b6)
        j=k//2
        if k%2: return d(j+2)*d(j)**3-d(j-1)*d(j+1)**3
        return d(j)*(2*y).inv()*(d(j+2)*d(j-1)**2-d(j-2)*d(j+1)**2)
    D=d(n)
    phi=x*D**2-d(n-1)*d(n+1)
    omega=(d(n+2)*d(n-1)**2-d(n-2)*d(n+1)**2)*(4*y).inv()
    assert D.a%p==0 and phi.a%p and omega.a%p
    assert omega**2==phi**3+A*phi**2*D**2+B*phi*D**4+C*D**6
    t=-phi*D*omega.inv()
    # Formal log(t)=t mod 169 since its degree-j coefficient is
    # in Z_13/j and t belongs to 13*Z_13<u>. The integral odd
    # ordinary sigma has sigma(t)/t in 1+t^2*Z_13[[t]].
    # Combine psi_n and t before taking logs, so psi_n=0 is harmless.
    L=scale(pow(n,-1,p),over13(t))
    H=scale(pow(n*n,-1,p),logdigit(phi))
    assert H==scale(2*pow(n*n,-1,p),logdigit(-omega*phi.inv()))
    return L,H

s=Aff(5,1)
rad=prod(z-s*s for z in (49,100,225))
# Hensel in the restricted series ring: 2*600 is a unit.
y=Aff(600,rad.b*pow(1200,-1,p))
assert y*y==rad
assert logdigit(s*Aff(5).inv())==(0,pow(5,-1,p))

for sign in [1,-1]:
    pts=[(25-s*s,sign*y),(44100*s**-2,sign*8820*y*s**-3)]
    coef=[0,-2*logdigit(s*Aff(5).inv())[1],0]
    ratios=[]
    for j,((roots,n,away),(x,w)) in enumerate(zip(curves,pts)):
        L,H=local(roots,n,x,w)
        h=(H[0]-sum(fs(m)*logdigit(l)[0] for l,m in away.items()))%p
        alpha=h*pow(L[0]*L[0],-1,p)%p
        ratios.append(scale(pow(L[0],-1,p),L))
        # Center at the base on the same sheet. Subtract the calibrated
        # global height alpha*(L(u)^2-L(0)^2) from the local change.
        c=1 if j==0 else -1
        coef[1]+=c*(H[1]-alpha*2*L[0]*L[1])
        coef[2]-=c*alpha*L[1]**2
        print("sheet,curve,L/13,local height/13,global base/13,alpha:",
              sign,j+1,L,H,h,alpha)
    coef=tuple(c%p for c in coef)
    assert coef==(0,8,4)
    zeros=[u for u in range(p) if sum(a*u**j for j,a in enumerate(coef))%p==0]
    print("sheet, coefficientwise rho/13, (root,derivative,relative MW residues):",
          sign,coef,[(u,(coef[1]+2*coef[2]*u)%p,
                      tuple((a+b*u)%p for a,b in ratios)) for u in zeros])
    assert zeros==[0,11] and (ratios[0][0]+11*ratios[0][1])%p==0
    # The exact centered series vanishes at u=0. Dividing by u
    # in Z_13<u> gives reduction 8+4u, a unit throughout u=0 mod 13.
    assert coef[1]!=0
```
