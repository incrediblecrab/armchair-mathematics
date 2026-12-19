```python
from fractions import Fraction as F
from math import comb, gcd, isqrt, lcm

# H=h+1 is the center of the second window. Turn 14 proved that its
# added endpoint pair cancels for h>=40,000,000. Pascal and the original
# window therefore give TWO exact equations on the SAME sparse support:
# sum s_i B(r_i)=1/2, sum s_i r_i^2 B(r_i)=0,
# B(r)=C(H,r)/C(H+r,r). No modular approximation is used here.
for H in range(2,35):
    for r in range(1,H):
        assert (F(comb(H-1,r),comb(H-1+r,r))
                == (1-F(r*r,H*H))*F(comb(H,r),comb(H+r,r)))

# At most four distinct offsets r1<...<R. One term cannot satisfy
# the second equation. Even the SECOND offset a=r2 satisfies a^2<10H:
# if r1^2<=H/4 then B(r1)>3/4, so the remaining mass is at least 1/4.
# Otherwise r1^2 B(r1)>H/32 since B(r1)>=1/8. If a^2>=10H the others
# have total second-moment mass <=3H*10/2^10, as x/2^x decreases.
assert F(3,2**10)<F(1,4) and F(30,2**10)<F(1,32)

# Remove the two greatest offsets v<R by solving the two equations.
# B(R) has denominator dividing 2*(R^2-v^2)*D, where D is a common
# denominator for the <=2 inner terms, all with offsets <=a.
# We may take D=C(H+a,a)*lcm(1,...,a): indeed
# C(H+a,a)*B(r)=C(H,r)*C(H+a,a-r)/C(a,r), and C(a,r)|lcm(1,...,a).
for a in range(1,45):
    L=lcm(*range(1,a+1))
    for r in range(a+1):
        H=3*a+1
        assert L%comb(a,r)==0
        assert (F(comb(H+a,a)*comb(H,r),comb(H+r,r))
                == F(comb(H,r)*comb(H+a,a-r),comb(a,r)))

def offset_bound(threshold):
    u=F(isqrt(10*threshold)+1,threshold)
    bits=0
    while 2**bits < 3*(1+u)/u:
        bits+=1
    # a/H<u; lcm(1,...,a)<=4^a. Also log2(2H^2)/H decreases
    # and (3*(1+x)/x)^x increases. Thus log2(den B(R))/H <= cost.
    cost=(bits+2)*u+F(1+2*(threshold-1).bit_length(),threshold)
    j=0
    while F(1,1<<(2*j+2))>cost:
        j+=1
    trace=[j]
    # B(R)<=2^(-R^2/H), and den B(R)>=(H/(16R))^R (turn 12).
    while j>4:
        k=j
        while F(j-4,1<<(k+1))>cost:
            k+=1
        if k==j:
            break
        j=k
        trace.append(j)
    return cost,trace

H0,H1=40_000_000,2**36
for H in (H0,H1):
    cost,trace=offset_bound(H)
    print("H threshold, log-denominator cost/H, successive R<H/2^j:",
          H,str(cost),trace,flush=True)
assert offset_bound(H0)[1][-1]>=3 and offset_bound(H1)[1][-1]>=15

# Two entire intervals must have no prime factor >2R:
#     [H-a+1,H] and [H+a+1,H+R].
# If p>2R divides H-t+1 with t<=a, all sites r>=t vanish modulo p.
# Only the center and at most one other site remain, which cannot
# satisfy the two equations (r^2 is a unit). If p divides H+t with
# a<t<=R, clear its full power; only sites r>=t remain. There are one
# or two of them. Their moment columns are independent mod p because
# (s-r)(s+r) is a unit. The intervals have total length R, including
# when the second interval is empty.
#
# For H>=2^36 the longer interval, length d>=R/2 and upper end N>=H,
# supplies a 2R-smooth C(N,d). Its log >= (R/2)*log(2H/R), whereas
# log C(N,d) <= pi(2R)*log(H+R) by the factorial valuation formula.
# H+1<=8R^2 by distance of 1/2 to an integer, hence H+R<3*(2R)^2.
# Use Rosser--Schoenfeld pi(x)<1.25506*x/log(x) for x>1.
assert H1//2>=2**34
ln2lo=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(5))
lower=16*ln2lo
upper=4*F(157,125)*(2+F(2,17))
assert lower>upper
print("Incompatible lower and upper bounds on 2*log C(N,d)/R:",
      str(lower),str(upper))
print("No extensible sparse middle signature at ANY H>=2^36.")

# The finite bridge also closes with an exact prime cover. Since R<H/8,
# both intervals are above 2R and d>=sqrt((H+1)/32). If preceding prime
# q<=9H/8 then sqrt(q)/6 <= sqrt(H/32). Thus a chain below will put an
# actual prime in the longer interval, even if its lower endpoint is prime.
from time import monotonic
from sympy import prevprime, isprime
start=monotonic()
q=int(prevprime(7*H0//8))
first=q
end=9*H1//8
count=1
maxgap=0
assert isprime(q) and F(9,8*36)==F(1,32)
while q<=end and monotonic()-start<225:
    step=isqrt(q)//6
    p=int(prevprime(q+step+1))
    assert q<p<=q+step and p<2**64 and isprime(p)
    maxgap=max(maxgap,p-q)
    q=p
    count+=1
print("Certified prime chain (first,last,count,max jump):",first,q,count,maxgap,
      "needed end:",end,"seconds:",round(monotonic()-start,1))
if q>end:
    print("GLOBAL: no deficit-four extension with <=4 nonzero reflected",
          "pair sums in the middle window for any h>=5; h<=4 was joined directly.")
else:
    print("Remaining chain must start at the printed last certified prime.")
```
