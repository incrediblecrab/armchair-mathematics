```python
from collections import Counter
from functools import lru_cache
from math import comb, isqrt, prod
from time import monotonic
import numpy as np

# Strengthen the central-band sieve: at most TWO of four selected offsets
# can lie in [1,T] if h>=150000 and 200*T^2<=h+1.
#
# Suppose three lie there. Their signed normalized weights differ from an
# integer by at most 3*T^2/(h+1), since 1-B(r)<=r^2/(h+1). Thus a fourth
# term B(r)>1/4 is necessary. It is the largest offset. As h+1<=8*r^2
# and B(r)<=2^(-r^2/h), we have r>=5*T and r^2<2h.
#
# Write B(r)=V/U with U=C(h+r,r), V=C(h,r). gcd(U,V) divides lcm(1..2r):
# if a prime exponent in BOTH exceeded floor(log_p(2r)), each binomial
# would have a positive factorial-valuation summand at some p^k>2r.
# The two adjacent disjoint intervals of length r would then both meet
# multiples of the smallest p^k>2r, impossible. Hence gcd(U,V)<=16^r.
#
# The reduced denominator is >= (sqrt(h/2)/16)^r > (4h)^T, whereas
# B(r)=+/-[1/2-sum of three near weights] has denominator dividing
# 2*prod_{i=1}^T(h+i) <= (4h)^T. The strict comparison is exactly
# (sqrt(h/2)/16)^5 > 4h, valid throughout this run.
H0 = 150_000
assert H0**3 > 2**49
for h in (30, 99, 150):
    from math import gcd, lcm
    L = 1
    for r in range(1,h+1):
        L = lcm(L,2*r-1,2*r)
        assert L % gcd(comb(h+r,r),comb(h,r)) == 0

@lru_cache(maxsize=1024)
def row(t):
    return tuple(comb(2*t,t-r) for r in range(t+1))

# Turn 9 excludes the left edge j<=h/100 in a minimal signature. For
# p=h-t with 200t<=h, the only visible coefficients are therefore at
# r<=t. The new two-site bound closes translates t=3,4 at once.
for t in (3,4):
    a = row(t)
    z = {0} | {s*b for b in a[1:] for s in (-1,1)}
    assert not any(a[0]//2-x in z for x in z)
    assert a[0]//2 + 2*max(z) < H0-t
print("New infinite families closed: h=p+3 and h=p+4 for every prime p and h>=5.",
      flush=True)

def screen(h, prime, stop):
    # Return the number of primes in a certificate of impossibility.
    # All coefficients are reduced at the same physical offsets r.
    ps = []
    p = h-25
    while len(ps)<6:
        while not prime[p]:
            p -= 1
        ps.append(p)
        t = h-p
        assert 200*t<=h
        if len(ps)==1:
            a = row(t)
            v = [x%p for x in a[1:]]
            mod = p
            target = a[0]*pow(2,-1,p)%p
        else:
            q = p
            a = row(t)
            missing = t-len(v)
            v.extend([0]*missing)
            inv = pow(mod,-1,q)
            v = [x+mod*((y-x)*inv%q) for x,y in zip(v,a[1:])]
            target += mod*((a[0]*pow(2,-1,q)-target)*inv%q)
            mod *= q
        z = {0} | set(v) | {(-x)%mod for x in v}
        if 200*t*t <= h+1:
            if not any((target-x)%mod in z for x in z):
                return len(ps),2
        else:
            pairs = {(x+y)%mod for x in z for y in z}
            left = z if 8*t*t < h+1 else pairs
            if not any((target-x)%mod in pairs for x in left):
                return len(ps),3 if left is z else 4
        p -= 1
    return 0,0

start = monotonic()
limit = 40_000_000
prime = bytearray(b'\1')*(limit+1)
prime[:2] = bytes(2)
for p in range(2,isqrt(limit)+1):
    if prime[p]:
        prime[p*p::p] = bytes((limit-p*p)//p+1)
P = np.frombuffer(prime, dtype=np.uint8)
shifts = [0,3,4,*range(5,25)]
totals = Counter()
unresolved = []
last = H0
for lo in range(H0+1,limit+1,100_000):
    if monotonic()-start > 225:
        break
    hi = min(lo+100_000,limit+1)
    done = np.zeros(hi-lo,dtype=np.uint8)
    for t in shifts:
        done |= P[lo-t:hi-t]
    totals["closed prime translates"] += int(done.sum())
    for i in np.flatnonzero(done==0):
        h = lo+int(i)
        k,v = screen(h,prime,limit)
        totals[(k,v)] += 1
        if not k:
            unresolved.append(h)
    last = hi-1
    if (last-H0) % 5_000_000==0:
        print("h through",last,"unresolved",len(unresolved),
              "seconds",round(monotonic()-start,1),flush=True)
assert sum(totals.values())==last-H0
print("Every h in", (H0+1,last), "tested; counts (prime count, visible-site cap):",
      dict(totals))
print("Unresolved h:",unresolved[:100],"total",len(unresolved))
print("Even m census through",2*(last if not unresolved else min(unresolved)-1),
      "seconds",round(monotonic()-start,1))
```
