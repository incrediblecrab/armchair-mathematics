```python
from fractions import Fraction as F
from math import isqrt
from time import monotonic
import numpy as np

# Test whether TWO sites among the first 32 central offsets are already
# impossible, even if the remaining two sites are unrestricted.
T, H0, H1 = 32, 40_000_000, 2**32

def denominator_bounds(H, e):
    # Remove the two smallest sites, assumed <=T. Their residual E differs
    # from a half-integer by at most 2T^2/(h+1), hence |E|>1/4.
    # B(r)=C(h,r)/C(h+r,r). The remaining one or two terms have least
    # offset a, largest R. Thus B(a)>1/8, a^2<3h, a/h<=2^-e.
    assert 8*T*T < H+1 and 3*(1 << (2*e)) <= H
    # The denominator of E divides 2*prod_{i=1}^T(h+i), and |E|<=5/2.
    # Consequently the denominator of B(R) is bounded by the same
    # product times C(h+a,a), whether or not a second outer term exists.
    bits = (3*((1<<e)+1)-1).bit_length()
    cost = F(bits,1<<e) + F(1 + T*((2*H-1).bit_length()),H)
    # log2(2h)/h decreases for h>=H. B(R)>=2^(-cost*h), while
    # B(R)<=2^(-R^2/h). Its reduced denominator is >=(h/(16R))^R
    # by the adjacent-binomial gcd bound in turn 12.
    j = 0
    while F(1,1<<(2*j+2)) > cost:
        j += 1
    trace = [j]
    while j>4:
        k = j
        while F(j-4,1<<(k+1)) > cost:
            k += 1
        if k==j:
            break
        j=k
        trace.append(j)
    return cost,trace

c0,t0=denominator_bounds(H0,11)
c1,t1=denominator_bounds(H1,15)
print("Threshold, log-denominator cost, certified R<h/2^j:",
      (H0,str(c0),t0),(H1,str(c1),t1),flush=True)
assert t0[-1]>=3 and t1[-1]>=14

# Choose the longer gap d=max(a,R-a)>=R/2. For the first gap use
# C(h,a), for the last use C(h+R,R-a). In the first gap, its entire
# >2R prime part divides the numerator of E, since BOTH outer terms
# contain these numerator factors and none of their denominators do.
# In the last gap, any such prime would give B(R) negative valuation
# with the other term and E integral, so no such prime is possible.
#
# The distance of 1/2 from the integers gives h+1<=4R^2+4T^2.
# For h>=H1 this gives 2R>=2^15, h+R<1.01*(2R)^2. In particular
# log(h+R)/log(2R) <= 2+1/1000. Twice the large-prime log cost divided
# by R is <=2*log(5*(2h)^T)/R; bound R>=sqrt(h)/3 and use monotonicity.
assert H1 > 2**30 + 4*T*T and H1 > 8*T*T
assert F(4*T*T, 1<<30) + F(1,1<<16) < F(1,100)
ln2lo=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(5))
assert F(1,100) < 15*ln2lo/1000
lower=15*ln2lo-F(1,16383)
upper=4*F(157,125)*F(2001,1000) + F(6*(2+T*33),isqrt(H1))
assert lower>upper
print("h>=2^32: incompatible bounds for twice log(gap binomial)/R:",
      str(lower),str(upper),flush=True)

# For the finite bridge, certify at least T+2 primes in either possible
# long interval. This is stronger than asking for just one prime: their
# product must exceed even the numerator bound 5*(h+T)^T.
assert (3*H0)**(T+2)*8**T > 5*4**(T+2)*(9*H0)**T
assert F(1,4)**2*(1-F(4*T*T,H0)) > F(6,25)**2
assert F(4,81)*F(9,8) < F(6,25)**2
# Thus d > (6/25)*sqrt(h), whereas (2/9)*sqrt(x) is smaller for
# x<=9h/8. R<h/8 implies all primes in either interval exceed 2R.
start=monotonic()
coverlo,coverhi=7*H0//8,9*H1//8
lo=coverlo-100_001
assert lo%2
end=coverhi+100_001
root=isqrt(end+2)
s=bytearray(b'\1')*(root+1)
s[:2]=bytes(2)
for p in range(2,isqrt(root)+1):
    if s[p]:
        s[p*p::p]=bytes((root-p*p)//p+1)
base=[p for p in range(3,root+1,2) if s[p]]
width=1<<20
tail=np.empty(0,dtype=np.int64)
first=None
count=maxjump=bad=0
while lo<end:
    N=min(width,(end-lo+1)//2)
    if N==0:
        break
    a=bytearray(b'\1')*N
    for p in base:
        j=((-lo*pow(2,-1,p))%p)
        if j<N:
            a[j::p]=bytes((N-1-j)//p+1)
    new=lo+2*np.flatnonzero(np.frombuffer(a,dtype=np.uint8))
    if first is None:
        first=int(new[0])
    count+=len(new)
    q=np.concatenate((tail,new))
    if len(q)>T+2:
        jump=q[T+2:]-q[:-T-2]
        bad+=int(np.count_nonzero(81*jump*jump>4*q[:-T-2]))
        maxjump=max(maxjump,int(jump.max()))
    tail=q[-(T+2):]
    lo+=2*N
    if monotonic()-start>235:
        break
print("Prime cover first, last, prime count, max 34-prime jump, bad jumps, seconds:",
      first,int(tail[-1]),count,maxjump,bad,round(monotonic()-start,1))
print("Entire bridge certified:",first<=coverlo and tail[0]>coverhi and not bad)
if first<=coverlo and tail[0]>coverhi and not bad:
    print("Every <=4-site signature at h>=5 has at most ONE offset r<=32,",
          "using the previous census through h=40000000.")
    # In particular h=p+2 sees only r=1,2 once the left edge is
    # excluded. No signed single coefficient in {4,1} is 3 mod a large p.
    print("New infinite exclusion: h=p+2 for every prime p with h>=5.")
```
