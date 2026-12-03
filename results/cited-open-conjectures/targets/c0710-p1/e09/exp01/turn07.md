```python
from math import gcd, isqrt, lcm, prod
from functools import lru_cache
import numpy as np
from sympy import primerange, factorint

# The common quartet at anchor b is b+{0,2,51,53}. Its three
# Kummer coordinates have fixed classes 102,106,2703, so its point is
# in T+2E(Q). Up to negation this means P=T+2nG, n an integer.
G=(-726,31350)
T=(102,5406)
A,B=2605,10404
Ilist=[((0,1,3,51,52,54),1),((0,1,2,51,53,54),0)]
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    z,w=Q
    if x==z:
        if (y+w)%p==0: return None
        h=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
    else:
        h=(w-y)*pow(z-x,-1,p)%p
    v=(h*h-A-x-z)%p
    return v,(h*(x-v)-y)%p

def mul(n,P,p):
    R=None
    while n:
        if n&1: R=add(R,P,p)
        P=add(P,P,p)
        n//=2
    return R

def mod(P,p):
    return tuple(z%p for z in P)

steps=[2,2,3,5,7,2,3,11,13,2,5,17,19,3,7,23,29,31,37,41,43,47]
Mmax=prod(steps)
charts=[]
for p in map(int,primerange(5,40000)):
    if 2*B*(A*A-4*B)%p==0: continue
    x=np.arange(p,dtype=np.int64)
    sq=np.zeros(p,dtype=bool)
    sq[x*x%p]=True
    f=(x*(x+4)*(x+2601))%p
    order=int(p+1+2*np.count_nonzero(sq[f])-p-np.count_nonzero(f==0))
    V=add(mod(G,p),mod(G,p),p)
    assert mul(order,V,p) is None
    m=order
    for ell in factorint(order):
        while m%ell==0 and mul(m//ell,V,p) is None: m//=ell
    if Mmax%m==0: charts.append((p,m,V))
print("good primes with ord(2G) dividing final modulus:",len(charts),flush=True)

for I,b in Ilist:
    print("I",I,"anchor",b,flush=True)
    M=1
    R=[0]
    used=set()
    transcript=[]
    for ell in steps:
        if len(R)*ell>300000:
            print("stopping before large lift"); break
        R=[r+i*M for i in range(ell) for r in R]
        M*=ell
        for p,m,V in sorted(charts,key=lambda it:(it[1],it[0])):
            if p in used or M%m: continue
            used.add(p)
            a=102*53%p
            h=pow(a,-1,p)
            def possible(n):
                P=add(mod(T,p),mul(n,V,p),p)
                if P is None:
                    # At O, x has a square leading coefficient.
                    vals=[(d-b)*h%p for d in I if d!=b]
                else:
                    t=(P[0]-102)*h%p
                    vals=[(1+(d-b)*t)%p for d in I]
                return all(z==0 or pow(z,(p-1)//2,p)==1 for z in vals)
            residues={r%m for r in R}
            allowed={r for r in residues if possible(r)}
            if len(allowed)<len(residues):
                before=len(R)
                R=[r for r in R if r%m in allowed]
                transcript.append((M,p,m,before,len(R)))
            assert 0 in R
        print(" M",M,"surviving classes",len(R),"gcd",gcd(M,*R),
              "minimum possible |nonzero n|",min([M]+[min(r,M-r) for r in R if r]),
              flush=True)
    print("effective sieve primes (modulus at use,p,period,#before,#after):",transcript)
    print("final residues:",R if len(R)<=150 else sorted(R)[:25],flush=True)
```
