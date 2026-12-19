```python
from math import gcd, isqrt, prod
from itertools import product
from sympy import divisors, factorint, integer_nthroot

# Both remaining sextets contain a translate of {0,2,51,53}.
# Its product projection is E: y^2=x(x+4)(x+2601), with
# x=102*(1+53*q/a_anchor). Certify a generator before an MW sieve.
A, B = 2605, 10404
roots = (0, -4, -2601)
tors_x = {0, -4, -2601, -102, 102}
def sf(n):
    assert n
    return (-1 if n<0 else 1)*prod(int(p) for p,e in factorint(abs(n)).items() if e%2)
def tors_class(x):
    if x is None:
        return (1,1)
    return tuple(sf(x-e if x!=e else prod(e-r for r in roots if r!=e)) for e in roots[:2])
TC = {tors_class(x) for x in tors_x|{None}}
def dbl(P):
    X,Z = P
    F = (X*X-B*Z*Z)**2
    G = 4*X*Z*(X*X+A*X*Z+B*Z*Z)
    d = gcd(F,G)
    return F//d,G//d
def H(P):
    return max(abs(P[0]),P[1])
def iter2(P,k):
    for _ in range(k):
        P=dbl(P)
    return P

# A uniform finite-place bound for the cancellation in duplication.
# If p|Z the homogeneous numerator is a unit. Otherwise enumerate
# exactly the common zeros modulo p^k until no disk remains.
D = 1
depths = {}
for p in sorted(int(p) for p in factorint(2*B*(A*A-4*B))):
    xs,m,k=[0],1,0
    while xs:
        M=m*p
        ys=[]
        for r,j in product(xs,range(p)):
            x=r+m*j
            if (x*x-B)**2%M==0 and 4*x*(x*x+A*x+B)%M==0:
                ys.append(x)
        if not ys:
            break
        xs,m,k=ys,M,k+1
    depths[p]=k
    D*=p**k
Cplus=max((1+B)**2,4*(1+A+B))
# archimedean max(|F|,|G|) >= H^4/5:
# for |x|<=51 or >=204 use F; in between use
# |G|/|x|^4 >= 4*(2605-204-204)/204^2 > 1/5.
L=5*D
print("duplication gcd depths",depths,"D",D,"upper factor",Cplus,flush=True)
print("torsion Kummer classes",sorted(TC))

# For x=X/n^2 in lowest terms, squarefree(X) divides B up to sign.
ds=[1]
for p in factorint(B):
    ds += [int(p)*d for d in ds]
def points(limit,denoms):
    for n in denoms:
        z=n*n
        if z>limit:
            continue
        for d0 in ds:
            for d in (d0,-d0):
                if gcd(n,d)!=1:
                    continue
                hi=limit if d>0 else min(limit,2601*z)
                for s in range(1,isqrt(hi//abs(d))+1):
                    if gcd(s,n)!=1:
                        continue
                    X=d*s*s
                    f=X*(X+4*z)*(X+2601*z)
                    if f>0 and isqrt(f)**2==f and not (z==1 and X in tors_x):
                        yield (X,z),isqrt(f)
candidates=[]
for bound in (1000,10000,100000,1000000):
    for P,y in points(bound,range(1,isqrt(bound)+1)):
        X,Z=P
        if (sf(X),sf(X+4*Z)) not in TC:
            candidates.append((P,y))
    if candidates:
        break
print("independent candidates in first successful height box",len(candidates),flush=True)
if candidates:
    # Prefer integral x to simplify the saturation check.
    (X,Z),Y=min(candidates,key=lambda item:(item[0][1],H(iter2(item[0],3))))
    G=(X,Z)
    print("G=(X/Z,Y/Z^(3/2))",(X,Z,Y),"Kummer",(sf(X),sf(X+4*Z)),flush=True)
    # The rank upper bound is one from turn 2. Independence mod 2
    # makes the index modulo torsion odd. If an odd prime divides it,
    # G=l*P for some rational P (odd multiplication permutes torsion).
    # At every p the formal group implies denom(x(P)) | denom(x(G)).
    # Write h*=lim 4^-k log H(2^k P). Then
    # log H - log(L)/3 <= h* <= log H + log(Cplus)/3.
    # An l-preimage must have 9*h*(P) <= h*(G).
    k=2
    HG=H(iter2(G,k))
    U=Cplus*HG**3
    hmax=(int(integer_nthroot(L,3)[0])+1)*(int(integer_nthroot(U,27*4**k)[0])+1)
    denoms=list(map(int,divisors(isqrt(Z))))
    print("all possible odd-prime preimages: H <=",hmax,"root denominators",denoms,flush=True)
    below=[]
    count=0
    for P,y in points(hmax,denoms):
        count+=1
        for m in range(1,6):
            h=H(iter2(P,m))
            if h**(27*4**k) > L**(9*4**k)*U**(4**m):
                break
        else:
            below.append((P,y))
    print("nontorsion abscissae in saturation check",count,
          "not certified above h*(G)/9",below)
    print("full generator modulo torsion certified:",not below)
```
