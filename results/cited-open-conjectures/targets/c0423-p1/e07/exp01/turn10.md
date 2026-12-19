```python
from fractions import Fraction
from math import gcd, isqrt, prod
import numpy as np
from sympy import factorint, primerange

# Bound the signed theta deficit on an entire interval, without selecting
# favorable Euler signs or large class numbers. The identity being tested is
# S=-d/(3h)=1-5*r_f/(12h); equality S=1, not a large |d|, is a miss.
N, K, block = 200_000_000, 128, 1_000_000
shifts = [5*(w//2)**2 if w%2 == 0 else 5*(w//2)*(w//2+1)+2
          for w in range(K+1)]
# t-25w² = 20j+2 or 20j+17 according to parity, with j=n-shifts[w].
# In the first case remove a factor of 2. The remaining odd number must
# be 1 mod 4, so a failed two-square test has an even positive number of
# 3-mod-4 primes of odd valuation. At least one is <= sqrt(number).
sieve = []
for p in primerange(3, isqrt(20*N+17)+1):
    if p%4 == 3:
        q, sign = p, 1
        while q <= 20*N+17:
            sieve.append((p, q, -pow(10,-1,q) % q, -17*pow(20,-1,q) % q, sign))
            q *= p
            sign = -sign

# No target slice is a square (it is 2 mod 5). Thus a represented slice
# gives >=8 ordered signed pairs unless it is twice a square, then >=4.
square_diag = np.array([(a*a-1)//10 for a in range(1,isqrt(10*N+1)+1,2)
                        if a*a % 10 == 1], dtype=np.int64)
def lower_arrays(start,end):
    size = end-start+1
    bad0,bad1 = np.zeros((2,size),dtype=np.int8)
    for p,q,r0,r1,sign in sieve:
        if p*p > 20*end+17:
            break
        if q <= 20*end+17:
            bad0[(r0-start)%q::q] += sign
            bad1[(r1-start)%q::q] += sign
    u0 = (bad0 == 0).astype(np.uint8)*2
    u1 = (bad1 == 0).astype(np.uint8)*2
    u0[(1-start)%2::2] = 0  # 10j+1 == 3 mod 4
    a,b = square_diag.searchsorted([start,end+1])
    u0[square_diag[a:b]-start] = 1
    if start < 0:
        u0[:-start] = 0
        u1[:-start] = 0
    return u0,u1  # lower bounds on r_2/4, positive iff represented

def r2(k):
    fac = factorint(k)
    if any(p%4 == 3 and e%2 for p,e in fac.items()):
        return 0
    return 4*prod(e+1 for p,e in fac.items() if p%4 == 1)

u0,u1 = lower_arrays(-100,3000)
for j in range(3001):
    for lo,k in [(int(u0[j+100]),20*j+2),(int(u1[j+100]),20*j+17)]:
        actual = r2(k)
        assert 4*lo <= actual and bool(lo) == bool(actual)

def blockers(n):
    t = 20*n+2
    return [(w,next((p,e) for p,e in factorint(t-25*w*w).items()
                    if p%4 == 3 and e%2)) for w in range(isqrt(t)//5+1)]

def exact_rf(n):
    t = 20*n+2
    return r2(t)+2*sum(r2(t-25*w*w) for w in range(1,isqrt(t)//5+1))

def h_ceiling(t):
    # For -4t fundamental, a reduced form [A,2b,C] has A<=sqrt(4t/3)
    # and b²=-t mod A; the number of roots is <= tau(A), including at 2.
    X = isqrt(4*t//3)
    m = isqrt(X)
    return 2*sum(X//j for j in range(1,m+1))-m*m

bands = [(2,5_000_000),(5_000_001,25_000_000),(25_000_001,100_100_000),
         (100_100_001,N)]
overall = []
for begin,end in bands:
    failures = {k:0 for k in (32,64,96,128)}
    min_partial = None
    min_full_fallback = None
    zeros = []
    for lo in range(begin,end+1,block):
        hi = min(end,lo+block-1)
        size = hi-lo+1
        start = lo-shifts[-1]
        a,b = lower_arrays(start,hi)
        offset = lo-start
        acc = a[offset:offset+size].astype(np.uint16)
        even,odd = 2*a,2*b
        for w in range(1,K+1):
            j = offset-shifts[w]
            acc += (odd if w%2 else even)[j:j+size]
            if w in failures:
                failures[w] += size-np.count_nonzero(acc)
        i = int(acc.argmin())
        if acc[i]:
            record = (4*int(acc[i]),lo+i)
            min_partial = record if min_partial is None else min(min_partial,record)
        else:
            I = np.flatnonzero(acc)
            if len(I):
                i = int(I[acc[I].argmin()])
                record = (4*int(acc[i]),lo+i)
                min_partial = record if min_partial is None else min(min_partial,record)
            for i in np.flatnonzero(acc == 0):
                n = lo+int(i)
                f = exact_rf(n)
                record = (f,n)
                min_full_fallback = (record if min_full_fallback is None
                                     else min(min_full_fallback,record))
                if not f:
                    zeros.append((n,blockers(n)))
    fmin,where = min(r for r in (min_partial,min_full_fallback) if r is not None)
    Hmax = h_ceiling(20*end+2)
    Smax = 1-Fraction(5*fmin,12*Hmax)
    print("inclusive n band:",(begin,end),"tested:",end-begin+1,
          "unsigned prefix misses at w<=32,64,96,128:",failures,flush=True)
    print("uniform certified r_f lower, first attaining its computed lower bound:",
          fmin,where,"independent full r_f there:",exact_rf(where))
    print("squarefree h upper, uniform rigorous upper on -4d/r3:",Hmax,Smax,
          "full equality certificates:",zeros,flush=True)
    overall.append((fmin,Smax,len(zeros)))

assert exact_rf(1) == 0 and blockers(1) == [(0,(11,1))]
print("outside-domain control:",(1,22,blockers(1)))
print("all-band minimum certified r_f, worst squarefree S ceiling, total misses n>1:",
      min(v[0] for v in overall),max(v[1] for v in overall),sum(v[2] for v in overall))
```
