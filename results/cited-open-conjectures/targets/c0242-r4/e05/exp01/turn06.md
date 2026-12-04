```python
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm

# Can the <=4-site search be reduced to FINITELY many h, without
# restricting the factorization of h? Certify an explicit upper cutoff.
#
# Write B(r)=C(h,r)/C(h+r,r). Delete zero subsums, so
# -1 + sum_i c_i B(r_i)=0 is minimal, c_i=+/-2,
# 0=r_0<r_1<...<r_s=R, s<=4. All proper prefix residuals are nonzero.

def integer_barriers(bits):
    # For h>=2^bits, certify r_i < h/2^e successively.
    # B(r)<=exp(-r^2/(h+1/2))<=2^(-r^2/h) for h>=2.
    # Before term i the residual for target 1/2 is >=1/(2 prod D_j)
    # with D_j=C(h+r_j,r_j), but is <=4 B(r_i).
    # If r_j<u*h, D_j <= [3(1+u)/u]^(u*h).
    logden = Q(0)
    exponents = []
    for _ in range(4):
        rhs = logden + Q(3, 1 << bits)
        e = 0
        if rhs >= 1:
            return exponents
        while Q(1, 1 << (2*(e+1))) > rhs:
            e += 1
        u = Q(1, 1 << e)
        assert u*u > rhs
        exponents.append(e)
        power = (3*((1 << e)+1)-1).bit_length()
        assert 1 << power >= 3*(1+u)/u
        logden += power*u
    return exponents

bits = next(b for b in range(960, 1201)
            if min(integer_barriers(b), default=0) >= 62
            and len(integer_barriers(b)) == 4)
print("For h >= 2^%d, certified successive offset bounds h/2^e:" % bits,
      integer_barriers(bits))

# Conversely R cannot be that small relative to h. Since 1-sum of
# factors' deficits <= their product, 1-B(r)<=r^2/(h+1).
# The distance of 1/2 from an integer gives h+1<=8R^2.
assert bits >= 960 and 8*(1 << 100)**2 < 1 << bits

# A gap d=b-a between successive offsets supplies TWO binomials:
# U=C(h+b,d), V=C(h-a,d). Clear denominators by prod_{t=1}^R(h+t).
# Terms at offsets <=a all contain prod_{t=a+1}^b(h+t); terms at
# offsets >=b all contain prod_{t=a+1}^b(h-t+1).
# A prime >2R dividing any h+t cannot divide any h-t'+1 (1<=t,t'<=R).
# Hence the entire >2R prime part of U divides the outer sum after
# removing its common factor prod_{t=1}^b(h-t+1). Likewise the >2R
# prime part of V divides the inner sum after removing prod_{t=a+1}^R(h+t).
# Both sums are nonzero by minimality.
#
# Choose U or V so the remaining product length v=min(R-b,a).
# Each summand is a product of TWO strings of consecutive integers with
# lengths i and v-i. All are divisible by D=gcd_i(i! (v-i)!).
# This divisor has no prime >2R. Moreover D>=v!/4^v: the lcm of the
# C(v,i) divides lcm(1,...,v) by the factorial valuation formula,
# and lcm(1,...,v)<=4^v. For the latter bound, induct by halving:
# L(v)/L(ceil(v/2)) divides C(v,floor(v/2)); for odd v the two
# equal middle coefficients give C(v,floor(v/2))<=2^(v-1).
L = 1
for v in range(1, 121):
    L = lcm(L,v)
    D = gcd(*(factorial(i)*factorial(v-i) for i in range(v+1)))
    assert factorial(v) % D == 0 and L % (factorial(v)//D) == 0
    assert D * 4**v >= factorial(v)

# Bound the <=2R prime part of either gap binomial by 2^(9R).
# Each individual prime power contribution is <=h+R<=9R^2,
# since v_p(C(N,k)) <= floor(log_p N). For p>(2R)^(3/4), p^3>9R^2,
# so these contribute at most L(2R)^2 <= 2^(8R).
# The smaller primes together cost <= R bits. Indeed if B=floor(log2 R)
# then their log2 cost is <= 2^(3(B+2)/4)*(2B+6) <= 2^B for B>=100.
assert 2**(100-6) >= (2*100+6)**4
assert 2*(2*100+6)**4 > (2*100+8)**4  # induction; ratio decreases
assert 2**9 * 2**100 > 9**4            # (2R)^9 > (9R^2)^4

# Put A=log2((h-R)/R). Either binomial is >=((h-R)/R)^d.
# After division by D the nonzero sum has size at most
# 9*(4e(h+R)/v)^v, interpreted as 9 when v=0.
# For h>=3R, (h+R)/(h-R)<=2 and 8e<32. Also v log2(R/v)<=R
# (e.g. maximize x log2(1/x) on [0,1]). Consequently
#     d*A <= 9R+4                              for an end gap,
#     d*A <= 9R+4 + v*A + 5v + R              for any gap.
# The archimedean bounds give R<h/2^62, hence A>61. With <=4 gaps,
# each interior gap has v no greater than one end gap. Sum the bounds.
Amin = 61
assert (1 << 62)-1 > (1 << Amin)
base = Q(19,2)  # 9R+4 <= 9.5R for R>=8
end = base/Amin
interior = end + (base + 5*end + 1)/Amin
total = 2*end + 2*interior
assert total < 1
print("Maximum end-gap/R:", end, "interior-gap/R:", interior)
print("Sum of all gaps/R at most", total, "< 1, contradicting their sum R.")
print("GLOBAL CUTOFF: no <=4-site first-window signature for any h >= 2^%d." % bits)
print("Not a full exclusion: the finite interval 150000 < h < 2^%d remains,"
      " apart from the prime powers already covered." % bits)
```
