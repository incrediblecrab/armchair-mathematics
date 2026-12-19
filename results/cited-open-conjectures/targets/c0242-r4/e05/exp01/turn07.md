```python
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod
from time import monotonic
from sympy import factorint, isprime, prevprime

# Extend the prime-power exclusion to h=c*p^a, with small cofactor c.
# Work with an inclusion-minimal signature. Turn 5 excluded j=0 in
# every such signature for h>=150000, not just for prime powers.
#
# (1+X)^(2c*p^a) == (1+X^(p^a))^(2c) mod p. Thus the terms at
# j=i*p^a must satisfy the compressed row equation modulo p. Since
# j=0 is forbidden, an exceptional p must divide a nonzero error below.
def exceptional_primes(c):
    w = [comb(2*c, i) for i in range(1, c)]
    errors = {abs(comb(2*c, c)-2*sum(x*y for x,y in zip(w, s)))
              for s in product((-1,0,1), repeat=c-1) if s.count(0) >= c-5}
    assert 0 not in errors
    return sorted({int(p) for d in errors for p in factorint(d)} | {2})

def offset_cutoff(c):
    # Same rational residual bounds as turn 6. Find a threshold above
    # which even the largest offset R is strictly smaller than h/c.
    for bits in range(20,180):
        logden = Fraction(0)
        exps = []
        for _ in range(4):
            rhs = logden + Fraction(3, 1 << bits)
            if rhs >= 1:
                break
            e = 0
            while Fraction(1, 1 << (2*e+2)) > rhs:
                e += 1
            exps.append(e)
            logden += Fraction((3*((1 << e)+1)-1).bit_length(), 1 << e)
        if len(exps)==4 and (1 << min(exps)) >= c:
            return bits, exps
    raise AssertionError(c)

# For h=c*p^a and 1<=r<p^a, v_p(B(r))=v_p(h)-v_p(r)>0:
# all factors h-i and h+i with 0<i<p^a have valuation v_p(i).
# Hence a signed sum of these B(r) cannot equal 1/2, even for p=2.
# This closes ALL exponents above offset_cutoff(c).

@lru_cache(maxsize=4096)
def certified(n):
    if n < 2**64:
        return bool(isprime(n))  # deterministic in this range
    if not isprime(n):
        return False
    # Pocklington with explicit factors and witnesses; an unproved
    # candidate is skipped, never used as a modulus.
    factors = factorint(n-1, limit=2000)
    good = 1
    for q, e in factors.items():
        q = int(q)
        if not certified(q):
            continue
        if not any(pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1
                   for b in range(2,70)):
            continue
        good *= q**int(e)
    assert (n-1) % good == 0
    return good*good > n

def below(x):
    q = int(prevprime(x))
    while not certified(q):
        q = int(prevprime(q))
    return q

def bridge(h):
    # First three archimedean barriers in turn 5 give at most one
    # selected j<=h/10. A prime 1.9h<q<=1.95h excludes even a single
    # j<=h/20: C(2h,j) is nonzero mod q but all other terms, including
    # the center, are zero. Certify the prime for this individual row.
    q = below(39*h//20+1)
    assert 19*h < 10*q and 20*q <= 39*h
    ps = []
    p = h+1
    for _ in range(8):
        p = below(p)
        ps.append(p)
        T = h-p
        assert 40*T <= h and 2*T < p
        # For p=h-t Lucas leaves only 0<=j<=2t (just excluded)
        # and the sites j=h-r, 1<=r<=t. CRT matches the SAME sites.
        mod = prod(ps)
        w = [0]*T
        target = 0
        for v in ps:
            t = h-v
            E = mod//v * pow(mod//v, -1, v)
            b = 1
            for i in range(t):
                w[t-i-1] += E*(2*b % v)
                b = b*(2*t-i)//(i+1)
            target += E*(b % v)
        z = list({0} | {s*b % mod for b in w for s in (-1,1)})
        pairs = {(a+b)%mod for i,a in enumerate(z) for b in z[:i+1]}
        if not any((target-v)%mod in pairs for v in pairs):
            return len(ps)
    return 0

start = monotonic()
cache = {}
for c in (2,3,4,5):
    exceptional = exceptional_primes(c)
    bits, exps = offset_cutoff(c)
    needed = set()
    for p in exceptional:
        h = c*p
        while h < 1 << bits:
            if h > 150000:
                needed.add(h)
            h *= p
    print("cofactor",c,"exceptional primes",exceptional,
          "threshold bits",bits,"barriers",exps,
          "finite bridge rows",len(needed),flush=True)
    tested = []
    for h in sorted(needed):
        if monotonic()-start > 235:
            break
        if h not in cache:
            cache[h] = bridge(h)
        tested.append(h)
    unresolved = [h for h in tested if not cache[h]]
    print("tested",len(tested),"bridge exclusions by prime count",
          {k:sum(cache[h]==k for h in tested) for k in sorted({cache[h] for h in tested})},
          "unresolved",unresolved,"untested",len(needed)-len(tested),
          "ALL h=c*p^a >=5 EXCLUDED:",len(tested)==len(needed) and not unresolved,
          "seconds",round(monotonic()-start,1),flush=True)
    if len(tested)<len(needed):
        break
```
