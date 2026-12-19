```python
from bisect import bisect_right
from itertools import accumulate
from math import isqrt
from sympy import integer_nthroot

# Both required equalities imply R(a,c)=(h_b-h_a)/(h_c-h_b).
# Put d=c-a, M=m+1, N=M+c. Cross-multiplication gives
# (2c+1)(c-b)(c+b+1) * perm(m-a,d)
#   = (2a+1)(b-a)(b+a+1) * perm(N,d).
# A prime p>2c+1 dividing perm(N,d) cannot divide the left:
# every difference between a denominator factor and a numerator factor
# lies in [2a+2,2c]. Thus binom(N,d) must be (2c+1)-smooth.

CMAX = 2**22 - 1
limit = 2*CMAX + 1
sieve = bytearray(b'\1')*(limit+1)
sieve[0:2] = b'\0\0'
for p in range(2,isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = b'\0'*((limit-p*p)//p+1)
primes = [p for p,on in enumerate(sieve) if on]
prefix = [0] + list(accumulate(p.bit_length() for p in primes))

def upper(L,U):
    # R(b,c)<1 forces M<2c^2: the adjacent w_{s+1}/w_s is
    # >=1 iff M>=2(s+1)^2. Likewise R(a,b)>1 forces M>2(a+1)^2.
    Nmax = 2*U*U+U
    # Legendre's formula: each p^j <= N adds at most 1 to v_p(binom(N,d)).
    # Count it at cost bit_length(p), an upper bound on log2(p).
    bits = 0
    for j in range(1,Nmax.bit_length()):
        root = int(integer_nthroot(Nmax,j)[0])
        bits += prefix[bisect_right(primes,min(2*U+1,root))]
    return bits

def lower(L,U):
    # x=a+1/2, y=b+1/2, z=c+1/2. The R(a,b) ceiling gives
    # x^2+xy+y^2 < z^2; hence a/c < 1/sqrt(3) < 7/12.
    # Split by k/32 <= a/c < (k+1)/32.
    bounds = []
    for k in range(19):
        alo = k*L//32
        dlo = max((5*L+11)//12, ((31-k)*L+31)//32)
        dhi = (32-k)*U//32
        # At R(a,c) equality,
        # sum_{i=a+1}^c log((M+i)/(M-i)) = log(S),
        # S=(2c+1)(c-b)(c+b+1)/[(2a+1)(b-a)(b+a+1)].
        # LHS >= d(c+a+1)/M, and log(S) < 0.7*bit_length(ceil(S)).
        num, den = (2*U+1)**2*U, (2*alo+1)*3*(2*alo+4)
        ell = ((num+den-1)//den).bit_length()
        # AM-GM: binom(N,d) >= [2(N-d+1)/(d+1)]^d, with N-d+1>M.
        # Bound the base using each of our two lower bounds on M.
        base = max(4*(alo+1)**2//(dhi+1),
                   20*dlo*(L+alo+1)//(7*ell*(dlo+1)))
        bounds.append(dlo*(base.bit_length()-1))
    return min(bounds)

failed = []
passed = 0
first = None
tight = None
L = 128
while L <= CMAX:
    U = min(CMAX,L + L//64)
    lb, ub = lower(L,U), upper(L,U)
    if lb <= ub:
        failed.append((L,U,lb,ub))
    else:
        passed += 1
        if first is None:
            first = (L,U,lb,ub)
        if tight is None or lb-ub < tight[0]:
            tight = (lb-ub,L,U,lb,ub)
    L = U+1

print("Exact smooth-binomial size test; ranges inclusive.")
print("passed blocks",passed,"failed blocks",len(failed),
      "first passing (L,U,lower_bits,upper_bits)",first)
print("last five inconclusive blocks",failed[-5:])
print("smallest positive bit margin",tight)
print("Every c from",failed[-1][1]+1 if failed else 128,"through",CMAX,
      "excluded for ALL m, a, b by size alone.")
```
