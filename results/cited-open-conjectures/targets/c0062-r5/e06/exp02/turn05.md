```python
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import factorial, lcm, prod
from collections import Counter
import sympy as sp

# Independent check in the original basis via Macdonald and HL orthogonality.
@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(min(n,cap),0,-1)
                 for p in parts(n-i,i))

def dominates(x,y):
    return all(a >= b for a,b in zip(accumulate(x+(0,)*len(y)),accumulate(y)))

def conjugate(x):
    return tuple(sum(i>=j for i in x) for j in range(1,x[0]+1))

# Character via the alternant for a Schur function in four variables.
# Both indices below are conjugated: the two sign characters cancel in Gram.
@cache
def char(beads, rho):
    if not rho:
        return int(beads == (3,2,1,0))
    h, rest = rho[0],rho[1:]
    total = 0
    for i,b in enumerate(beads):
        c = b-h
        if c<0 or c in beads:
            continue
        moved = tuple(sorted(beads[:i]+(c,)+beads[i+1:],reverse=True))
        total += (-1)**sum(c<d<b for d in beads)*char(moved,rest)
    return total

def data(a):
    lam,mu = (4,2)+(1,)*(a-1),(3,2)+(1,)*a
    n = sum(lam)
    rho = parts(n,n)
    shapes = sorted(z for z in rho if dominates(lam,z))
    chars = []
    for z in shapes:
        b = conjugate(z)+(0,)*4
        beads = tuple(b[i]+3-i for i in range(4))
        chars.append([char(beads,rr) for rr in rho])
    zs = [prod(r**m*factorial(m) for r,m in Counter(rr).items()) for rr in rho]
    return lam,mu,shapes,rho,chars,zs

def gram(dat,q,t):
    lam,mu,shapes,rho,chars,zs = dat
    fac = [Fraction(1-q**r,1-t**r) for r in range(1,sum(lam)+1)]
    weights = [prod(fac[r-1] for r in rr)/z for rr,z in zip(rho,zs)]
    den = lcm(*(w.denominator for w in weights))
    # A common nonzero scale does not affect either orthogonalization or extraction.
    w = [v.numerator*(den//v.denominator) for v in weights]
    weighted = [[c*v for c,v in zip(row,w)] for row in chars]
    return sp.Matrix([[sum(a*b for a,b in zip(row,col)) for col in chars]
                      for row in weighted])

def monic(G,shapes,target):
    i = shapes.index(target)
    ix = [j for j,z in enumerate(shapes) if z != target and dominates(target,z)]
    v = sp.zeros(len(shapes),1)
    v[i] = 1
    if ix:
        sol = G.extract(ix,ix).inv()*(-G.extract(ix,[i]))
        for j,c in zip(ix,sol):
            v[j] = c
    return v

def cert(a,k,t):
    u,A = t**k,t**a
    qi = lambda n: (t**n-1)//(t-1)
    X = (1+2*u+2*u**2+2*u**3+2*u**4+2*u**5
         +t*(2+3*u+3*u**2+u**3+u**5)+t*t*u**5)
    Y = (1+3*u+4*u**2+4*u**3+4*u**4+4*u**5
         +t*(1+3*u+5*u**2+5*u**3+4*u**4+3*u**5)+t*t*(u**3+u**4+u**5))
    Z = t*u**4*(t+1)*(2*u+1)
    V = t*t*(3*u**4+7*u**3+9*u**2+6*u+3)
    W = t*t*(2*u**2+u+1)*(2*u**2+2*u+1)
    H = t**3*(u+1)*(2*u**2+u+1)
    B = u**6*(1+t)*qi(a+1)*((t+2)*qi(a+1)+2*qi(a))
    B += qi(k)*(A*X+qi(a)*Y+qi(a)**2*Z
                +qi(k)*(A*V+qi(a)*W)+qi(k)**2*A*H)
    return u*prod(qi(i) for i in range(1,a+1))*B

for s in (1,2,3,4,6,8):
    a=3*s-2
    dat=data(a)
    lam,mu,shapes=dat[:3]
    for t,k in ((2,2),(3,5),(2,19)):
        q=t**k
        G0,Gq=gram(dat,0,t),gram(dat,q,t)
        v,w=monic(Gq,shapes,lam),monic(G0,shapes,mu)
        h=prod((q**(row-j)*t**(sum(r>=j for r in lam[i+1:])+1)-1)//(t-1)
               for i,row in enumerate(lam) for j in range(1,row+1))
        actual=h*(v.T*G0*w)[0]/(w.T*G0*w)[0]
        assert actual==cert(a,k,t)
        if (s,k)==(2,2):
            print("original-basis value at s=2,k=2,t=2:",actual,flush=True)
    print("exact original-basis matches: s =",s,"size =",sum(lam),
          "Schur downset size =",len(shapes),flush=True)
```
