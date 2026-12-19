```python
from math import gcd, isqrt
from fractions import Fraction
from functools import lru_cache
import numpy as np
from sympy import primerange

# For deeper Pell orbits, extract the largest q supported on primes <= 997.
# This gives an actual q, but not necessarily the largest unrestricted q.
J = 2_000_000
primes = list(map(int, primerange(2, 998)))
seeds = [(u,v) for u in range(2,65) for v in range(1,u)
         if gcd(u,v) == 1 and (u-v)%2 and 0 < abs(u*u-6*u*v+v*v) <= 127]

def matmul(A,B,n):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)

@lru_cache(maxsize=16384)
def Ap(j,n):
    if not j:
        return (1,0,0,1)
    A=Ap(j//2,n)
    A=matmul(A,A,n)
    return matmul(A,(6,-1,1,0),n) if j%2 else A

def term(j,n,U,V):
    a,b,c,d=Ap(j,n)
    return (a*U+b*V)%n,(c*U+d*V)%n

period={}
for l in primes:
    u,v=6%l,1
    m=1
    while v:
        u,v=(6*u-v)%l,u
        m+=1
    assert Ap(m,l)==(u,0,0,u) and u
    period[l]=m

def lift(arr,U,V,l,j,m,mod,depth,kind):
    # This entire progression has l^depth | L(A^j seed). A^m is
    # scalar mod l^depth, so the next lifting condition is affine mod l.
    if depth % (2 if kind==2 else 4) == 0:
        sl=arr[j::m]
        assert int(sl.max()) <= (2**64-1)//l
        sl *= np.uint64(l)
    n=mod*l
    x,y=term(j,n,U,V)
    z=(x,y,x-y)[kind]%n
    assert z%mod==0
    f=z//mod
    if j+m>J:
        if f==0:
            lift(arr,U,V,l,j,m*l,n,depth+1,kind)
        return
    a,b,c,d=Ap(m,n)
    xx,yy=(a*x+b*y)%n,(c*x+d*y)%n
    zz=(xx,yy,xx-yy)[kind]%n
    assert zz%mod==0
    slope=((zz//mod)*pow(a,-1,l)-f)%l
    if slope:
        i=(-f*pow(slope,-1,l))%l
        if j+i*m<=J:
            lift(arr,U,V,l,j+i*m,m*l,n,depth+1,kind)
    elif not f:
        for i in range(min(l-1,(J-j)//m)+1):
            lift(arr,U,V,l,j+i*m,m*l,n,depth+1,kind)

best=None
largest=None
first=None
over=0
for U,V in seeds:
    h=abs(U*U-6*U*V+V*V)
    arr=np.full(J+1,2,dtype=np.uint64)  # 16 in T
    for l in primes:
        m=period[l]
        x,y=U%l,V%l
        for j in range(m):
            if not x:
                lift(arr,U,V,l,j,m,l,1,0)
            elif not y:
                lift(arr,U,V,l,j,m,l,1,1)
            elif x==y:
                lift(arr,U,V,l,j,m,l,1,2)
            x,y=(6*x-y)%l,x
    j=int(arr.argmax())
    q=int(arr[j])
    rec=(q,j,U,V,h)
    if largest is None or rec>largest:
        largest=rec
    hits=np.flatnonzero(arr>10**7)
    over+=len(hits)
    if len(hits):
        j=int(hits[0])
        rec=(j,int(arr[j]),U,V,h)
        if first is None or rec<first:
            first=rec

    # Directly cross-check the sieve, and score all early terms exactly.
    x,y=U,V
    for j in range(64):
        p=x+y
        T=16*x*y*(x-y)**2
        q=int(arr[j])
        assert p**4-h*h==T and T%q**4==0
        k=T//q**4
        assert all(k%l**4 for l in primes)
        if isqrt(k)**2!=k:
            R=Fraction(q**9,h**6*p**3*T)
            if best is None or R>best[0]:
                best=(R,j,U,V,p,q,k,h)
        x,y=6*x-y,x

# For j>=64, p>5^j, h<=127, and T>p^4/2, uniformly over all seeds.
assert 2*largest[0]**9*best[0].denominator < 5**(7*64)*best[0].numerator
print("smooth primes <=",primes[-1],"seeds",len(seeds),"j=0..",J,
      "visits",len(seeds)*(J+1),"visits with q>10^7",over)
print("maximum smooth-denominator R among nonsquare k (R,j,U,V,p,q,k,h)",best)
print("largest (q,j,U,V,h)",largest,"first over 10^7 (j,q,U,V,h)",first)

def certificate(q,j,U,V,h):
    n=q**4
    x,y=term(j,n,U,V)
    assert 16*x*y*(x-y)**2%n==0
    # A nonsquare residue of uv makes T, and therefore k=T/q^4, nonsquare.
    for l in primes[1:]:
        x,y=term(j,l,U,V)
        if pow(x*y%l,(l-1)//2,l)==l-1:
            break
    else:
        return print("no small-prime nonsquare certificate",q,j,U,V)
    assert j>=64 and 2*h*h*q < 2**(6*j)  # 2h^2 q < p^3: Legendre
    E=14*j-(2*q**9).bit_length()
    print("q,j,U,V,h; nonsquare modulus,uv residue; R<2^-E",
          q,j,U,V,h,l,x*y%l,E)
certificate(*largest)
if first:
    j,q,U,V,h=first
    certificate(q,j,U,V,h)
```
