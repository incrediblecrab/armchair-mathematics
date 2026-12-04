```python
from fractions import Fraction as Q
from math import comb, factorial, gcd, isqrt, lcm

# Remove the 3.27-million-prime chain from the global certificate.
# Instead of using only the longer of the two forced 2R-smooth
# intervals, use BOTH. Their disjoint numerators fit inside 2R sites,
# so a prime power exceeding 2R contributes to at most one binomial.

def series(y):
    z = (y-1)/(y+1)
    assert 0 <= z <= Q(1,3)
    s = 2*sum(z**(2*k+1)/(2*k+1) for k in range(12))
    err = 2*z**25/(25*(1-z*z))
    return s,s+err

l2,u2 = series(Q(2))
def logs(x):
    x=Q(x)
    assert x>=1
    k=0
    while x>=2:
        x/=2
        k+=1
    v,w=series(x)
    return k*l2+v,k*u2+w
def lo(x): return logs(x)[0]
def hi(x): return logs(x)[1]
def micro_up(x): return -((-x.numerator*10**6)//x.denominator)
def micro_down(x): return (x.numerator*10**6)//x.denominator

H0=40_000_000
# With H=h+1 and endpoint cancellation as established, write a=r_2,
# R=r_s. Improve a^2<10H to a^2<7H using the unrounded exponent:
# B(r)<=exp(-.99*r^2/H). If r_1^2<=H/4, the other sites must have
# total mass >=1/4. Otherwise their second moment mass must be >=H/32.
# If a^2>=7H, both fail, since x exp(-.99x) decreases for x>=7.
assert Q(H0,1)/(H0+Q(1,2)) > Q(99,100)
assert Q(693,100) > max(hi(12),hi(21*32))
assert 7*2380**2 <= H0

# Turn 15's two-equation elimination gave
# den(B(R)) <= 2H^2 * C(H+a,a) * 4^a.
# Since a/H<1/2380, the following bounds its natural log divided by H.
# log(2H^2)/H decreases; x*log(4e(1+x)/x) increases.
cost=(hi(2*H0**2)/H0 + (1+hi(4*2381))/2380)
assert Q(99,100*64)>cost   # B(R)>=1/den, so R/H<1/8.

# gcd(C(H+R,R),C(H,R)) <= lcm(1,...,2R) <= 16^R.
# Also log(R!) <= R log R - R + 1 + log R by integration.
# Thus, for t=R/H, log(den)/H >= t*(1-log(16t))-(1+log H)/H.
# The displayed function of t is concave, so its minimum over
# [1/1200,1/8] occurs at an endpoint.
den_lower = min((1+lo(75))/1200, (1-hi(2))/8) - (1+hi(H0))/H0
assert den_lower > cost
print("For H>=40000000: log(den B(R))/H <=", micro_up(cost),
      "millionths, but >=",micro_down(den_lower),
      "millionths if R/H>=1/1200. Hence R<H/1200.")

# P = C(H,a)*C(H+R,R-a). Its numerator intervals are (H-a,H] and
# (H+a,H+R]; neither can have a prime >2R by the two moment equations.
# For p<=2R, Legendre's formula bounds the exponent in P by
# floor(log_p(H+R)) + floor(log_p(2R)). At each power <=2R at most
# two carries contribute. At each higher power at most one contributes
# because the two disjoint numerator intervals cannot both meet it.
for H in range(10,65):
    for R in range(2,min(H,16)):
        for a in range(1,R+1):
            P=comb(H,a)*comb(H+R,R-a)
            assert lcm(*range(1,H+R+1))*lcm(*range(1,2*R+1)) % P == 0

# R>=2200 by H+1<=8R^2. Therefore H+R < (2R)^2*(2+1/(4R)),
# log(H+R)/log(2R)<2.09. Use pi(x)<(157/125)x/log x and L(2R)<=16^R.
assert H0 > 8*2200**2
assert hi(Q(201,100)) < Q(9,100)*lo(4400)
upper = 2*Q(157,125)*Q(209,100) + hi(16)
# In the other direction each of the R numerator factors is >=H-R.
# Use the factorial bound in both denominators, with 0!=1 if a=R.
lower = 1+lo(1199)-2*(1+hi(2200))/2200
assert lower > upper
print("Incompatible bounds on log(P)/R, in millionths:",
      "lower >=",micro_down(lower),"upper <=",micro_up(upper))
print("No extensible sparse middle signature for any H>=40000000;",
      "the global proof no longer needs the long prime chain.")
```
