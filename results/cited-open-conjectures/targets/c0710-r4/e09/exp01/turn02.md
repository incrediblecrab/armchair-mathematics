```python
from itertools import combinations, product
from math import gcd, prod, isqrt
from fractions import Fraction
from sympy import factorint

S = (0,3,4,10,13)
Ds = list(combinations(S,4))
def model(D):
    dif = [i-D[0] for i in D[1:]]
    K = prod(dif)
    R = sorted(-K//u for u in dif)
    h = prod(p**(k//2) for p,k in factorint(gcd(R[1]-R[0],R[2]-R[0])).items())
    return K,h,-R[0],tuple((e-R[0])//h**2 for e in R)

for p in (11,17,19,23,29,31,37,41,43,47):
    sq = {x*x%p for x in range(p)}
    fibers = []
    for a,q in [(1,t) for t in range(p)]+[(0,1)]:
        vals = [(a+q*i)%p for i in S]
        # a,q are projective: allow either common square class
        if any(all(u*v%p in sq for v in vals) for u in range(1,p)):
            fibers.append((a,q,2**(4-vals.count(0))))
    print(p, "slope fibers (#projective root disks)",fibers)

def dbl(P,E):
    if P is None or P[1]==0: return None
    x,y=P; a=-sum(E); b=sum(u*v for u,v in combinations(E,2))
    m=(3*x*x+2*a*x+b)/(2*y)
    z=m*m-a-2*x
    return z,m*(x-z)-y

for D in Ds:
    K,h,C,E=model(D)
    P=(Fraction(C,h*h),Fraction(K,h**3))
    assert P[1]**2==prod(P[0]-e for e in E)
    seq=[P]
    for _ in range(3): seq.append(dbl(seq[-1],E))
    print("map",D,"x=(C+K*q/(a+q*i))/h^2","i,K,h,C,E",D[0],K,h,C,E,
          "constant x and doublings",[str(T[0]) if T else 'O' for T in seq])

# Exhaust all small rational slopes by parametrizing the first three roots.
# For normalized r0=1 and z=(r4-1)/(r3-1), the nonconstant solution is
# r3-1=(8-6z)/(3z²-4); both signs of each root are allowed.
slopes=set()
for v in range(1,151):
    for u in range(-150,151):
        if gcd(u,v)!=1: continue
        den=3*u*u-4*v*v
        x=den+(8*v-6*u)*v
        A=3*den*den
        Q=x*x-den*den
        if not Q: continue
        if all((t:=3*(A+i*Q))>=0 and isqrt(t)**2==t for i in S):
            slopes.add(Fraction(Q,A))
print("nonconstant slopes q/a, |u|,v<=150:",sorted(slopes))
```

