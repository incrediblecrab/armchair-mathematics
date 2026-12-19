```python
from math import comb, gcd, isqrt, prod
from fractions import Fraction
from sympy import primerange

# A=x_left^2-N, B=N-x_right^2, C=2N(N-1).
# The scaled fourth test at U=x^2-N is U^2-(4N-8)U-C.
# Simultaneous zeros imply LA=RB and (A+B)LA=C(L+R-1), hence
# L=BC/((A+B)(C-AB)). Its reduced denominator is <6*N^3 if A<2*N.
# Also A(A+B)=C*(1+(A/B)*(1-1/R)).
# 0<1-1/R<=sum_i (2t-2i-1)/(2t^2+t-i)<=B/(2N), 0<=i<q.
# With B<N this gives N<=A<2N, i.e. sqrt(2)t<=t+p<sqrt(3)t.

limit = 16384
# gcd of the two length-p products defining L divides
# (p-1)! * lcm(1,...,2*t+2*p-1): at any prime, remove a term of
# maximal valuation in each interval; the remaining valuation is at
# most v((p-1)!), and the smaller maximal prime power divides a
# nonzero cross-interval difference.
mmax = 4*limit
jump = [1]*(mmax+1)
for prime in primerange(2, mmax+1):
    power = prime
    while power <= mmax:
        jump[power] = prime
        power *= prime
lcm_bits = [0]*(mmax+1)
lcm = 1
for m in range(1, mmax+1):
    lcm *= jump[m]
    lcm_bits[m] = lcm.bit_length()

counts = dict(dimensions=0, gap_cases=0, bound_excluded=0, exact_excluded=0,
              denominator_survivors=0, full_test_hits=0)
first_exact = None
last_exact_t = None
smallest_margin = None
for t in range(48, limit, 3):
    N = 4*t*t
    a = N//2-t
    C = 2*N*(N-1)
    cap = 6*N**3
    low = (isqrt(2*t*t)+1-t) | 1
    high = isqrt(3*t*t)-t
    if high % 2 == 0:
        high -= 1
    counts['dimensions'] += 1
    counts['gap_cases'] += (high-low)//2+1
    span = 2*max(1, t//128)
    for lo in range(low, high+1, span):
        hi = min(high, lo+span-2)
        gain = (2*t*t//hi).bit_length()-1
        # den(L) >= (2*t*t/hi)^lo / lcm(1,...,2*t+2*hi-1).
        if lo*gain-lcm_bits[2*(t+hi)-1] >= cap.bit_length():
            counts['bound_excluded'] += (hi-lo)//2+1
            continue
        for p in range(lo, hi+1, 2):
            u = prod(range(a-p+1, a+1))
            v = prod(range(N-a+1, N-a+p+1))
            d = v//gcd(u, v)
            if first_exact is None:
                first_exact = (t,p,d,cap)
            last_exact_t = t
            if smallest_margin is None or d*smallest_margin[3] < smallest_margin[2]*cap:
                smallest_margin = (t,p,d,cap)
            if d > cap:
                counts['exact_excluded'] += 1
                continue
            counts['denominator_survivors'] += 1
            L = Fraction(u,v)
            A = 4*p*(2*t+p)
            R = Fraction(1)
            for q in range(1,t):
                R *= Fraction(N-a-q+1,a+q)
                B = 4*q*(2*t-q)
                if q>=3 and q%2 and L*A==R*B and (A+B)*L*A==C*(L+R-1):
                    counts['full_test_hits'] += 1
                    print('CANDIDATE',t,p,q)
print(counts)
print('first exact (t,p,den(L),cap):',first_exact)
print('smallest den(L)/cap among exact checks:',smallest_margin)
print('last t needing an exact product gcd:',last_exact_t)
assert counts['gap_cases'] == sum(counts[k] for k in
    ('bound_excluded','exact_excluded','denominator_survivors'))

# For t>=limit, p>2t/5 and p<t, hence 2(t+p)<7p. Using lcm(1..m)<=4^m
# gives den(L)>(2t/4^7)^p >= 2^p. On 2^k<=t<2^(k+1), the cap
# 384*t^6 < 2^(9+6*(k+1)); floor(2*2^k/5) already exceeds this
# exponent at k=14 and grows by more than 6 at every subsequent step.
print('unbounded tail: first dyadic lower and upper exponents',
      2*(2**14)//5, 9+6*(14+1))
```
