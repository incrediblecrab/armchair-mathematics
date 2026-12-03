```python
from math import comb, isqrt
from fractions import Fraction as F
from itertools import product
from collections import Counter

# Asymptotic unequal splits: fix p and let q tend to infinity. Write the
# small-block weight as lambda*sqrt(q) and divide squared costs by q.
# If both gains are nonzero, the two axis lower bounds are 1-o(1) and
# axis(p)*lambda^2. There is also a mixed lower bound:
#
# Let j be the highest small-block Newton order whose coefficient varies
# across the q+1 rows of the Boolean 0/1 table. If j=0 then either every
# row is the same or every row is constant. Otherwise the difference of
# two rows is nonconstant ternary of degree <=j. The order-j coefficient
# itself is a nonconstant integer sequence bounded by 2^p. By the
# two-prime period argument, its degree is >=(2/3-o(1))*q: for d<=c*q,
# c<2/3, take two distinct primes in (c*q,(c+epsilon)*q), by the PNT.
# For q large these exceed 2^(p+1); their modular periods lift to actual
# periods, giving >=d roots of the difference polynomial as in Turn 9.
# The two-dimensional triangular basis change from Newton to symmetric
# Walsh implies a supported profile with both degrees at least these.
#
# The upper envelope for the normalized gain converges UNIFORMLY in lambda
# to E|Z+lambda*S_p|, with Z standard normal: the tests in the q-block
# variable are 1-Lipschitz, and the CLT plus bounded second moments gives
# Wasserstein-1 convergence. Find how large j needs to be, with rational
# closed-interval certificates for the Gaussian expectation.

step=512
D=2**30
K=6*step
L=2*D*step**2
tail=(L+10**7-1)//10**7
# For x>=0, E|Z+x|-x = sqrt(2/pi)*integral_x^infty (v-x)*exp(-v²/2)dv.
# Bound the part v>=6 by sqrt(2/pi)*exp(-18)<10^-7. On a partition
# cell use its left-endpoint density bound, integrating (v-x) exactly.
assert sum(F(18**i, __import__('math').factorial(i)) for i in range(41))>10**7
dens=[]
for h in range(K):
    y=F(h*h,2*step**2)
    s=z=F(1)
    for i in range(1,33):
        z=z*y/i
        s+=z
    v=F(798*D,1000)/s   # 0.798 > sqrt(2/pi)
    dens.append((v.numerator+v.denominator-1)//v.denominator)
excess=[tail]*(K+1)
mass=0
for h in reversed(range(K)):
    excess[h]=excess[h+1]+2*mass+dens[h]
    mass+=dens[h]

def cap(p):
    N=1<<p
    a=sum(comb(p,k)*abs(p-2*k) for k in range(p+1))
    b=0
    d=(a*a-1)//(N*N)
    for k in range(p//2,-1,-1):
        v=p-2*k
        w=comb(p,k)*(1 if v==0 else 2)
        a-=w*v
        b+=w
        if b<N:
            d=max(d,(a*a-1)//(N*N-b*b))
    return d

def degree(v):
    e=-1
    for i in range(len(v)):
        if v[0]:
            e=i
        v=[b-a for a,b in zip(v,v[1:])]
    return e

def check(p):
    # For 10..100, Turn 10 established no nonconstant ternary sequence
    # of degree <=cap(p). For smaller p compute the exact minimum here.
    jlo=cap(p)+1 if p>=10 else min(
        degree(v) for v in product((-1,0,1),repeat=p+1) if min(v)!=max(v))
    k=max(r for r in range(2,p+2) if all(r%i for i in range(2,isqrt(r)+1)))-1
    if p in (3,9):
        k=p  # exact axis values from the meet-in-the-middle test
    w=[(p-2*i,comb(p,i)*(1 if p==2*i else 2)) for i in range(p//2+1)]
    N=1<<p
    mu=sum(v*c for v,c in w)
    # lambda>=8: E|Z+lambda*S_p| <= 1+lambda*E|S_p|.
    assert (N+8*mu)**2<64*k*N*N
    den=N*L
    want=1
    worst=None
    for h in range(8*step):
        # lambda in [h/step,(h+1)/step]. Gaussian gain envelope is even
        # and convex in lambda. Use its right endpoint, costs at its left.
        upper=(h+1)*mu*(L//step)+sum(
            c*excess[min(K,(h+1)*v)] for v,c in w)
        sq=upper**2
        if 1000*sq<999*den**2 or sq*step**2<k*h*h*den**2:
            continue
        assert h
        req=((200*sq-133*den**2)*step**2)//(200*den**2*h*h)+1
        if req>want:
            want=req
            worst=h
    return jlo,want,worst

passed=[]
left=[]
slack=Counter()
for p in range(2,101):
    j,need,h=check(p)
    slack[j-need]+=1
    if j>=need:
        passed.append(p)
    else:
        left.append((p,j,need,h))
print("Fixed small-block sizes excluded for ALL sufficiently large q:",passed)
print("Remaining (p,certified minimum mixed order,needed,hard lambda*512):",left)
print("Mixed order margin histogram:",sorted(slack.items()))
```
