```python
from math import gcd, prod
from functools import lru_cache
from sympy import factorint, primerange
from fractions import Fraction as F

# Can the empty (2,52) slope list be certified for ALL denominators?
# Bound ranks on the same fourth-anchor curves by rational 2-isogeny descent.
# For y^2=x(x^2+a*x+b), a possible image squareclass k has k | b
# squarefree and Z^2=k*U^4+a*U^2*V^2+(b/k)*V^4, gcd(U,V)=1.
# The dual coefficients are (-2*a, a^2-4*b), and the product of the
# two image sizes is 2^(rank+2).
@lru_cache(None)
def squares(m):
    return {i*i % m for i in range(m)}

def local(k,a,b,p,m):
    sq = squares(m)
    h = b//k
    # V unit => scale V to 1; otherwise U unit => scale U to 1.
    for u in range(m):
        t = u*u % m
        if ((k*t+a)*t+h) % m in sq:
            return True
    for v in range(0,m,p):
        t = v*v % m
        if ((h*t+a)*t+k) % m in sq:
            return True
    return False

def images(a,b,primes):
    divs = [1]
    for p in factorint(abs(b)):
        divs += [p*k for k in divs]
    if b < 0 or (a>0 and a*a>4*b):
        divs += [-k for k in divs]
    mods = []
    for p in primes:
        m = p
        while m <= 8192:
            mods.append((m,p))
            m *= p
    allowed, excluded = [], {}
    for k in sorted(divs):
        for m,p in sorted(mods):
            if not local(k,a,b,p,m):
                excluded[k] = m
                break
        else:
            allowed.append(k)
    return allowed,excluded

def add(P,Q,a,b):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    z,w=Q
    if x==z and y==-w: return None
    h=((3*x*x+2*a*x+b)/(2*y)) if x==z else (w-y)/(z-x)
    t=h*h-a-x-z
    return t,h*(x-t)-y

for A,B in [(1,2808),(1,675),(2,2754)]:
    roots=[0,A,-B]
    bad=sorted(factorint(2*A*B*(A+B)))
    orders=[]
    for p in primerange(3,60):
        if p in bad: continue
        n=1
        for x in range(p):
            z=x*(x-A)*(x+B)%p
            n += 1 if z==0 else (2 if z in squares(p) else 0)
        orders.append((p,n))
    print("E =", (A,B), "good reductions (p,#E)",orders,
          "torsion order divides",gcd(*(n for p,n in orders)))
    for r in roots:
        h,j=[s-r for s in roots if s!=r]
        a,b=-(h+j),h*j
        L,exc=images(a,b,bad)
        M,excdual=images(-2*a,a*a-4*b,bad)
        bound=(len(L)*len(M)).bit_length()-1-2
        print("origin",r,"squareclass survivors",L,M,"rank <=",bound)
        if (A,B,r)==(1,675,0):
            print("excluded class -> obstructing modulus:",exc,excdual)
            if bound==0:
                P=(F(27),F(702))
                tor2=[None]+[(F(i),F(0)) for i in roots]
                assert add(P,P,a,b) in tor2 and P not in tor2
                tor=tor2+[add(P,T,a,b) for T in tor2]
                upper=gcd(*(n for p,n in orders))
                assert len(set(tor))==upper
                print("complete rational x-list (including infinity):",
                      [None if T is None else str(T[0]) for T in tor])
                print("positive (2,52) anchor slopes s=(x-27)/(52*27):",
                      sorted({(x-27)/(52*27) for T in tor if T is not None
                              for x in [T[0]] if x>27}))
```
