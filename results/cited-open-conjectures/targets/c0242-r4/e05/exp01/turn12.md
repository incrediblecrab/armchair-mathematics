```python
from fractions import Fraction as Q
from math import isqrt
from time import monotonic
from sympy import prevprime, isprime

# Can the sparse census be made global for one or two sites?
# B(r)=C(h,r)/C(h+r,r). For s<=2, let a and R be the least and greatest
# selected offsets. The distance from 1/2 to an integer gives h+1<=4R^2.
# B(a)>=1/4, so a^2<=2h by B(r)<=2^(-r^2/h).
# For s=2, B(R)=|1/2 +/- B(a)| is nonzero and has reduced denominator
# <=2*C(h+a,a); its value is therefore >=1/(2*C(h+a,a)).
# For s=1 the same inequalities hold directly since B(R)=1/2.

def bounds(H, e):
    assert H >= 2*(1 << (2*e))
    u = Q(1,1<<e)
    b = (3*((1<<e)+1)-1).bit_length()
    cost = b*u + Q(1,H)
    # a/h<=u; log2(2*C(h+a,a))/h <= cost.
    j = 0
    while Q(1,1<<(2*j+2)) > cost:
        j += 1
    trace = [j]
    # The reduced denominator of B(R) is >=(h/(16R))^R, since
    # gcd(C(h,R),C(h+R,R)) divides lcm(1,...,2R)<=16^R.
    while j>4:
        k = j
        while Q(j-4,1<<(k+1)) > cost:
            k += 1
        if k==j:
            break
        j = k
        trace.append(j)
    return cost,trace

H0,H1 = 40_000_000,1<<32
c0,t0 = bounds(H0,12)
c1,t1 = bounds(H1,15)
print("Threshold, log-denominator cost, successive R<h/2^j:",H0,c0,t0)
print("Threshold, log-denominator cost, successive R<h/2^j:",H1,c1,t1)
assert t0[-1]>=3 and t1[-1]>=14

# An end gap supplies a 2R-smooth binomial. In the first gap of length
# a take C(h,a). A prime >2R in its numerator would divide every B(r)
# p-adically, contrary to target 1/2. In the last gap of length R-a
# take C(h+R,R-a). A prime >2R in its numerator gives B(R) negative
# valuation while B(a) and the target are p-integral. Use the longer
# gap d>=R/2, including d=R=a for a singleton.
#
# Either binomial is >=((h-R)/d)^d >=(2*(h-R)/R)^(R/2);
# x log((h-R)/x) increases up to R when h>=4R.
# Its log is at most pi(2R)*log(h+R) by the factorial valuation formula.
# Use the classical explicit Rosser--Schoenfeld inequality
# pi(x)<1.25506*x/log(x) for x>1, rounded UP to 157/125.
# For h>=2^32, 2R>=2^16 and h+R<2*(2R)^2.
# The resulting two log bounds contradict one another.
ln2lo = 2*sum(Q(1,(2*k+1)*3**(2*k+1)) for k in range(5))
log_lower = 15*ln2lo-Q(1,16383)  # log(2*(2^14-1)), using log(1-x)>=-x/(1-x)
log_upper = 4*Q(157,125)*(2+Q(1,16))
assert log_lower > log_upper
print("For h>=2^32, incompatible lower and upper bounds on twice log(binomial)/R:",
      str(log_lower), str(log_upper),flush=True)

# For 40,000,000<h<2^32, a prime in the longer end interval is >2R
# since R<h/8. Its length is >=R/2>=sqrt(h+1)/4. Certify the existence
# of such a prime for every interval, without iterating individual h:
# build ascending primes covering [7*H0/8,9*H1/8] with next gap <=sqrt(q)/5.
# If q<=h+R then sqrt(q)/5 < sqrt(h)/4 because 9*16<8*25.
start = monotonic()
q = int(prevprime(7*H0//8))
first = q
end = 9*H1//8
count = 1
maxgap = 0
assert isprime(q) and 9*16 < 8*25
while q <= end:
    step = isqrt(q)//5
    p = int(prevprime(q+step+1))
    # SymPy primality is deterministic here (well below 2^64).
    assert q<p<=q+step and p<2**64 and isprime(p)
    maxgap = max(maxgap,p-q)
    q = p
    count += 1
    if count%200000==0:
        print("Prime cover through",q,"seconds",round(monotonic()-start,1),flush=True)
print("Certified prime cover: first,last,number of primes,largest step:",
      first,q,count,maxgap,"seconds",round(monotonic()-start,1))
print("Global classification for <=2 sites: only h=1,2, with normalized",
      "signed j+1 signatures (1,) and (-1,2), respectively.")
print("In particular all <=4-site solutions at h>=5 must be inclusion-minimal:",
      "a zero subsum needs >=3 distinct weights, leaving at most one for the target.")
```
