```python
from math import isqrt, factorial
from itertools import combinations_with_replacement
from fractions import Fraction
import sympy as sp

# Extend the single-chain test to ANY number of prefix chains. If their
# proper masks split into two channels with no edges across, fold each
# channel by Hamming weight to one arm of C_(2d). Both channels must
# contain a singleton. The bottom and top are shared, the top is unique.
# This includes arbitrary permutations with a common first AND last bit,
# arbitrary multiplicities, and selective edges, not just complete joins.
#
# An upward path from a bottom vertex to the top, then the reverse of an
# upward path from the other channel's singleton, protects a P_(2d).
# Peel other vertices of degree <=4. With q surviving extras there are
# either none or q>=3, since the degree at any site is <=2+q.
#
# Simplify the exact local certificate. At a site let c=#extras, and let
# z count extras in the other sites within distance 2 on the folded cycle.
# Every neighbor degree <=2+c+z. Temporarily credit the protected vertex
# with degree at least 2; the two path ends overcharge 2R by at most
# 2-sqrt(2). After zero-sum transfers phi(x)=4/9*(sqrt(1+x)-1), the
# site's gain over 1 in 2R is at least
# G(c,z)=(sqrt(2)+c*sqrt(5))/sqrt(2+c+z)
#          +4/9*(sqrt(1+z)-4*sqrt(1+c)+3)-1.
# We now certify this without a solver or a large cutoff.
S = 10**7
Q = 9*S
def rt(x):
    return isqrt(x*S*S)
def up(x):
    return isqrt(x*S*S-1)+1
def gain(c,z):
    den=2+c+z
    return (9*(isqrt(2*S*S//den)+c*isqrt(5*S*S//den))
            +4*(rt(1+z)-4*up(1+c)+3*S)-Q)

# c=0: G(0,0)=0; for z>=1 the derivative is nonnegative because
# 16(2+z)^3>=162(1+z). Check the constant and all higher coefficients.
x=sp.symbols("x")
assert min(sp.Poly(16*(3+x)**3-162*(2+x),x).all_coeffs())>=0
assert gain(0,1)>0

# For c>=24 put t=sqrt(1+c)>=5 and u=sqrt(1+z)/t. Then
# G >= t*(sqrt(5)/sqrt(1+u^2)+4*u/9-16/9) + 1/3 - 1/t,
# using sqrt(5)-sqrt(2)<1. The bracket is >=1/10. After squaring
# for 0<=u<=169/40 this is exactly the positive polynomial below;
# for larger u the linear term alone suffices.
P=sp.Poly(40500-(169-40*x)**2*(1+x*x),x)
zeros=P.count_roots(0,sp.Rational(169,40))
assert P.eval(0)>0 and zeros==0
large=Fraction(1,2)+Fraction(1,3)-Fraction(1,5)
assert large>Fraction(3,5)
print("large-c polynomial roots in critical interval:",zeros,
      "uniform gain for c>=24:",large)

# For 1<=c<=23 and z>=1024 drop the positive reciprocal term.
far=4*(rt(1025)-4*up(24)+3*S)-Q
uniform=min([far]+[gain(c,z) for c in range(1,24) for z in range(1024)])
assert 4*uniform>3*Q//5
print("uniform positive-site gain for c<=23:",Fraction(uniform,Q),
      "four such sites pay both endpoints")

# At most three occupied sites, every size <24: z at a site is at most
# the total copies at the OTHER occupied sites. Enumerate all partitions,
# using integer lower bounds on the radical sum (no floating point).
bounds={(c,k):min(gain(c,z) for z in range(k+1))
        for c in range(1,24) for k in range(47)}
for h in (1,2,3):
    score,part=min((sum(bounds[c,sum(p)-c] for c in p),p)
                   for p in combinations_with_replacement(range(1,24),h)
                   if sum(p)>=3)
    print("occupied sites",h,"worst certified total gain",Fraction(score,Q),
          "partition",part)
    assert score>3*Q//5
assert 2*S-rt(2)<3*S//5

# If peeling removes every extra, the residual graph is C_(2d) or P_(2d).
# In the path case, look at the first positive-edge restoration. Its k<=4
# new edges go to path vertices and/or isolates. An isolate gives >=1/2
# outright. Otherwise k<=3 since only 3 protected sites are accessible.
# The degree increase at each path neighbor h<=3 costs <1/(2*sqrt(h))
# on surviving edges. Thus delta R >= (sqrt(k)-k/2)/sqrt(3).
for k in (1,2,3):
    increase=(sp.sqrt(k)-sp.Rational(k,2))/sp.sqrt(3)
    assert sp.simplify(increase-(sp.Rational(3,2)-sp.sqrt(2))).is_positive
print("first path-restoration lower bound:",1-sp.sqrt(3)/2,
      "> path deficit:",sp.Rational(3,2)-sp.sqrt(2))

# Quantify which pairs of chains the folding certificate covers, even
# when the two permutations do not share their first and last bits.
# For the identity and pi, forward prefixes have no cross-channel contact
# with reverse prefixes iff every proper pi-prefix avoids the closed
# Hamming-one neighborhood of the proper identity suffixes. Complementation
# verifies the other direction. Count such permutations by subset DP.
def separated(d):
    top=(1<<d)-1
    forbidden=set()
    for k in range(1,d):
        suffix=top^((1<<k)-1)
        forbidden.add(suffix)
        forbidden.update(suffix^(1<<j) for j in range(d))
    forbidden.discard(0)
    forbidden.discard(top)
    dp=[0]*(top+1)
    dp[0]=1
    for v in range(1,top+1):
        if v in forbidden:
            continue
        x=v
        while x:
            bit=x&-x
            dp[v]+=dp[v^bit]
            x-=bit
    return dp[top]

for d in (3,4,5,6,8,10,12,16,18):
    n=separated(d)
    print("dimension",d,"permutations with directly separated channels",
          n,"of",factorial(d),"fraction",Fraction(n,factorial(d)))
```
