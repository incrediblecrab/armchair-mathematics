```python
from math import isqrt, perm
from fractions import Fraction as Q

# If both ratios hold, put M=m+1, N=M+c, d=c-a. Then
# (2c+1)(h_c-h_b) perm(m-a,d) = (2a+1)(h_b-h_a) perm(N,d).
# Consequently no prime p>2c+1 can divide any of N-d+1,...,N:
# the factors in the left prefactor are <=2c+1, and the difference
# between any right and left falling-product factors is in [2a+2,2c].
# In particular, if N has a preceding prime (possibly N) at distance
# g<d and that prime exceeds 2c+1, the whole packet is impossible.

C = 3492
Nmax = 2*C*C+C-1
prime = bytearray(b'\1')*(Nmax+1)
prime[:2] = b'\0\0'
for p in range(2,isqrt(Nmax)+1):
    if prime[p]:
        prime[p*p::p] = b'\0'*((Nmax-p*p)//p+1)

last = 2
completed_gap = max_age = survivors = crossings = first_eq = hits = 0
last_c_tested = 0
for c in range(1,C+1):
    # R(b,c)<1 implies M<2c^2. R(a,b)>1 implies M>2(a+1)^2.
    U = 2*c*c+c-1
    while True:
        p = prime.find(b'\1',last+1,U+1)
        if p == -1:
            break
        completed_gap = max(completed_gap,p-last-1)
        last = p
    g = max(completed_gap,U-last)
    max_age = max(max_age,g)
    if U < 4098+c:
        continue
    assert g < 4097-c  # N-g>2c+1 for every admissible N.
    # Only d<=g remains. The Rab ceiling also gives a/c<1/sqrt(3)<7/12.
    for a in range(max(1,c-g),(7*c-1)//12+1):
        if (c-a)%2:
            continue
        for b in range(a+3,c-2,2):
            ab, bc = (b-a)*(b+a+1), (c-b)*(c+b+1)
            if (2*b+1)*bc <= (2*a+1)*(ab+bc):
                continue
            lo, hi = max(4097,c+1,2*(a+1)**2), 2*c*c-2
            if lo > hi:
                continue
            survivors += 1
            last_c_tested = c
            A,B,v = (2*c+1)*(ab+bc),(2*b+1)*ab,c-b
            def cmp(m):
                return A*perm(m-b,v)-B*perm(m+c+1,v)
            if cmp(lo)>0 or cmp(hi)<0:
                continue
            crossings += 1
            while lo<hi:
                mid=(lo+hi)//2
                if cmp(mid)<0:
                    lo=mid+1
                else:
                    hi=mid
            if cmp(lo):
                continue
            first_eq += 1
            m = lo
            rab = Q((2*b+1)*perm(m-a,b-a),(2*a+1)*perm(m+b+1,b-a))
            rbc = Q((2*c+1)*perm(m-b,v),(2*b+1)*perm(m+c+1,v))
            assert rbc == Q(ab,ab+bc)
            if rab == Q(ab+bc,bc):
                hits += 1
                moments = [sum((-1)**((m+s)%2)*(1+(-1)**j)*w
                               *Q((m+s+1)*s**j-(m-s)*(s+1)**j,2*s+1)
                               for s,w in ((a,1/rab),(b,Q(1)),(c,rbc)))
                           for j in range(5)]
                assert moments[:4] == [0]*4 and moments[4]
                print("HIT (m,a,b,c), Rab, Rbc, centered moments/w_b:",
                      (m,a,b,c),rab,rbc,list(map(str,moments)),flush=True)

print("All c=1..3492, Nmax",Nmax,"maximum distance to preceding prime",max_age,
      "remaining triples tested",survivors,"largest c needing root test",last_c_tested,
      "crossings",crossings,"Rbc exact",first_eq,"both exact",hits,flush=True)

# Close the infinite tail beyond turn 3, with exact rational constants.
# Let theta2(x)=sum_{p<=x} log2(p). Then theta2(x)<=2x:
# induct on integers; for 2k use binom(2k,k)<=2^(2k), and for
# 2k+1 use binom(2k+1,k)<=2^(2k) for primes in (k+1,2k+1].
# By smoothness and Legendre, log2 binom(N,d) is at most
# sum_{j>=1, 2^j<=N} theta2(min(2c+1,N^(1/j))).
c0,t0 = 2**22,22
assert 4*(2*c0*c0+c0) < 9*c0*c0  # N<(9/4)c^2 for c>=c0.
# Write t=floor(log2 c)>=22. There are <2t+4 exponents. For j>=3,
# N^(1/j)/c <= (9/(4*2^t))^(1/3).
# (2t+4)*(9/(4*2^t))^(1/3) decreases: next linear-factor ratio
# is at most 50/48, strictly below 2^(1/3).
assert 50**3 < 2*48**3
assert (2*t0+4)**3 * Q(9,4*c0) < Q(2,5)**3
# j=1 costs <=4c+2; j=2 costs <=3c; all higher powers cost <4c/5.
upper_slope = 4+3+Q(4,5)

# binom(N,d) >= (N/d)^d. As above, d>5c/12.
# If a>=c/4, then N/d > 2(a+1)^2/c > c/8 >= 2^19.
lower_large_a = Q(5,12)*(t0-3)
# Otherwise d>3c/4. The joint equality gives
# log(S) = sum_{i=a+1}^c log((M+i)/(M-i)) > d(c+a+1)/M,
# S=(2c+1)(h_c-h_b)/[(2a+1)(h_b-h_a)] < c^3.
# Thus N/d > c/(3 log c) > 2^t/(3(t+1)) >= 2^12;
# the last lower bound increases with t.
assert c0 > 3*(t0+1)*2**12
lower_small_a = Q(3,4)*12
assert (min(lower_large_a,lower_small_a)-upper_slope)*c0 > 2
print("All c>=2^22: upper log2 binom <=",upper_slope,"*c + 2;",
      "lower >",lower_large_a,"*c if a>=c/4, else >",lower_small_a,"*c.")
```
