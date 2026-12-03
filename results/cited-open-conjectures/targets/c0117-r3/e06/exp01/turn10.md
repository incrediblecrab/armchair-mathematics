```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod

# Improve the large-column proof from k >> a^(3/4) to k >= 64*(a+2)^(2/3),
# a=s-k. The key is an L^2 bound on the density of the tilted RSK law.
@cache
def parts(n):
    if not n:
        return ((),)
    return tuple((j,)+v for j in range(1,n+1) for v in parts(n-j)
                 if not v or j>=v[0])

@cache
def f(v):
    if not v:
        return 1
    return sum(f(v[:i]+((x-1,) if x>1 else ())+v[i+1:])
               for i,x in enumerate(v) if i+1==len(v) or x>v[i+1])

@cache
def sums(v):
    cs = [j-i for i,x in enumerate(v) for j in range(x)]
    return sum(cs),sum(c*c for c in cs)

def R(k,v):
    if v and v[0]>k:
        return Q(0)
    return prod((Q(k+i-x,k+i) for i,x in enumerate(v,1)),start=Q(1))

@cache
def A(k,a):
    return sum((comb(k+a,a)*f(v)*R(k,v))**2 for v in parts(a))

def ceilroot3(x):
    lo,hi = 0,1
    while hi**3<x:
        hi *= 2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<x:
            lo=mid
        else:
            hi=mid
    return hi

# Under ordinary Plancherel growth, E[c | parent]=0 and E[c^2 | parent]=a.
# Unconditionally E[c^4]=2a^2-a: the regular trace of J_{a+1}^4 counts
# identity words of length four in star transpositions (a+2*a*(a-1)).
# Thus ||S1||_2^2=binom(a,2), ||S2||_2 <= sum_{i<a} sqrt(2i^2-i) <= a^2,
# for S1=sum of contents and S2=sum of their squares.
for a in range(1,30):
    shapes=parts(a)
    w=[f(v)**2 for v in shapes]
    assert sum(w)==factorial(a)
    assert sum(n*sums(v)[0]**2 for n,v in zip(w,shapes))==factorial(a)*comb(a,2)
    assert sum(n*sums(v)[1] for n,v in zip(w,shapes))==factorial(a)*comb(a,2)
    assert sum(n*sums(v)[1]**2 for n,v in zip(w,shapes))<=factorial(a)*a**4
    m4=0
    for v in shapes:
        for i,x in enumerate(v):
            if i+1<len(v) and x==v[i+1]:
                continue
            p=v[:i]+((x-1,) if x>1 else ())+v[i+1:]
            m4+=f(p)*f(v)*(x-1-i)**4
    assert m4==factorial(a)*(2*(a-1)**2-(a-1))

# Let h0=k/(k+1), h(c)=(k-c)/(k+1-c). R multiplies by h(c) at each
# up-step; it is absorbed at zero on first exceeding width k. For k>=8,
# g(x)=(x/(x+1))^4 lies below its tangent at k for every x>=0:
# g is concave on [2,infinity), and on [0,2] even the tangent's value
# at zero exceeds g(2). Taking x=k-c gives E[R^4] <= h0^(4a).
assert Q(8,9)**4*(1-Q(4,9))>Q(2,3)**4

# Conversely assume k^3>=64^3*b^2, b=a+1. With probability >=3/8,
# S2<=2a^2 and S1<=0 (Markov and transpose symmetry). On this event
# all |c|<=k/2: a more extreme box entails S2>=sum_{j<=floor(k/2)} j^2
# > k^3/32. Taylor's inequality log h(c)>=log h0-c/(k*(k+1))-8c^2/k^3
# gives E[R^2]/h0^(2a)>1/3. Therefore ||R^2/E[R^2]||_2 < 3.
assert Q(3,8)*(1-Q(32,64**3))>Q(1,3)
density_checks=0
for a in range(25):
    for k in (8,16,ceilroot3(64**3*(a+1)**2)):
        h0=Q(k,k+1)
        vals=[(f(v)**2,R(k,v)**2/h0**(2*a)) for v in parts(a)]
        mean=sum(w*x for w,x in vals)/factorial(a)
        ms=sum(w*x*x for w,x in vals)/factorial(a)
        assert ms<=1
        if k**3>=64**3*(a+1)**2:
            assert mean>Q(1,3) and ms<9*mean**2
        density_checks+=1
print("Exact Plancherel moment rows:",29,"; density checks:",density_checks)

# The density on an edge (parent, ordinary up-step) is the same as on its
# parent. Cauchy-Schwarz therefore gives tilted E|S1(child)|<=3b and
# E S2(child)<=3b^2. A bad parent has width or height >floor(k/2).
# Its ordinary probability is <=2*(8a/q^2)^q<=2*4^-q, q=floor(k/2)+1,
# by the subsequence union bound. Hence tilted P(bad)<=5*2^(-k/2)<=k^-3.
assert 5*64**3<=2**32 and Q(65,64)**6<2

# On a good parent all child contents satisfy |c|<=k/2. Conditional mean
# zero and variance a imply |E(h-h0)|<=2a/k^3, E[(h-h0)^2]<=4a/k^4.
# For V=sum_child 1/(k-c)^2, H=prod_child(1-1/(k-c)^2),
# |V-b/k^2|<=2|S1|/k^3+16*S2/k^4 by Taylor, |H-1+V|<=V^2/2<=8b^2/k^4.
# Insert these in U=E h^2, L=E[h*(2k+b-b/k)+k*h*(H-1+b/k^2)].
# A bad edge costs <=1 for U and <=2k+b for L, defining H=0 if h=0.
# For Psi=h0*(2k+b-b/k), this proves
# b|U-h0^2|<=5b^2/k^3+b/k^3,
# |L-Psi|<=10b/k^2+58b^2/k^3+(2k+b)/k^3.
C=64
eU=Q(6,C**3)
eL=Q(12,C**2)+Q(59,C**3)
margins=(1-Q(2,C+1)-2*eL,1-2*eL,Q(C,C+1)**2-3*eU)
assert min(margins)>0
print("Uniform errors (L, b*U):",eL,eU)
print("Uniform margins (size L, column L, normalized TP2):",*margins)

checks=0
for a in range(24):
    b=a+1
    for k in (ceilroot3(C**3*(a+2)**2),2*ceilroot3(C**3*(a+2)**2)+1):
        def rates(k,a):
            x=A(k,a+1)
            return ((a+1)*x/((k+a+1)**2*A(k,a)),
                    (x-A(k-1,a+1))/A(k,a))
        u,l=rates(k,a)
        h0=Q(k,k+1)
        psi=h0*(2*k+b-Q(b,k))
        assert abs(l-psi)<=eL and b*abs(u-h0*h0)<=eU
        assert rates(k,a+1)[1]-l>=margins[0]
        if a:
            uc,lc=rates(k+1,a-1)
            assert lc-l>=margins[1] and b*uc-(b-1)*u>=margins[2]
        checks+=1
print("Independent exact hook checks at and beyond the new boundary:",checks)

# In a full convolution with deficit r>=2, all needed adjacent comparisons
# start at deficit <=r-2 and column >=n+1-r (including unpaired size steps).
# Thus (n+1-r)^3>=64^3*r^2 suffices for ALL m. Print the precise new size
# threshold beside the earlier two sufficient thresholds.
for r in (10**6,10**9,10**12,10**18):
    u=ceilroot3(C**3*r*r)
    from math import isqrt
    t=isqrt(isqrt(r))
    t+=t**4<r
    print("r, new n_min, previous n_min:",r,r-1+u,min(2*r-1,r-1+64*t**3))
```
