```python
from collections import Counter
from functools import lru_cache
from math import gcd
import sympy as s

# At 2, use the whole ramified block, not just subsets of the modular
# factor degrees. For an odd m | p+-1 let theta=zeta_m+zeta_m^-1.
# L_p(theta)=theta, so T(theta)=2 unless theta=-1 (the cancelled m=3).
# Over the unramified 2-adic field containing theta, translation by theta
# makes the block Eisenstein: its constant term has valuation 1 and its
# reduction is a power of t. Other blocks evaluate to units there.
@lru_cache(None)
def orbit(m):
    u, d = 2 % m, 1
    while u not in (1, m-1):
        u, d = 2*u % m, d+1
    return d, int(s.totient(m)) // (2*d)

def profile(p):
    data = []
    a, b = ((v & -v) for v in (p-1, p+1))
    # The trace of zeta_1 is 2. Its reduction has multiplicity (a+b-2)/2.
    data.append((1, (a+b-2)//2, 1))
    for k, e in ((p-1, a), (p+1, b)):
        for m in s.divisors(k//e):
            if m == 1:
                continue
            r, number = orbit(m)
            multiplicity = e - int(m == 3)
            if m == 3:
                v = abs(1 + (p if p % 3 == 1 else -p))
                assert multiplicity == 1 or v % 4 == 2
            data.append((m, r*multiplicity, number))
    assert sum(deg*num for _,deg,num in data) == p-2
    assert [m for m,deg,_ in data if deg%2] == [3]
    return data

t = s.Symbol("t")
X = s.Poly(t,t,domain=s.ZZ)
a, b = 2*X**0, X
for p in range(2, 100):
    a, b = b, X*b-a
    if p < 5 or not s.isprime(p):
        continue
    T = ((2*X+1)*b+X).exquo(X*(X+1))
    raw = Counter((g.degree(),e) for g,e in T.set_modulus(2).factor_list()[1])
    check = Counter()
    for m, block, num in profile(p):
        r = 1 if m == 1 else orbit(m)[0]
        check[r, block//r] += num
    assert check == raw
print("2-adic block profile cross-checked against complete reductions through p=97.")

# Necessary degree window for a monic trace factor. The previous energy
# argument works on 1601..49999 with separation 3/p, smoothing 1/(8p):
# |2t+1| <= 12/(p-3), |2L_p+1| <= 2*(2^5+1)+1 in the forbidden disk.
# E/D < L+0.3, L=log(8p), using log M(f)<0.06934 and D<=2p.
# The same loss log(25/24) gives d < (25/9)*L*(L+0.3).
from fractions import Fraction as Q
assert Q(12,1598)*67 < 1 and 3/(1-Q(3,1601)) < 5*Q(69,100)
assert 2*Q(6934,100000)+Q(3202,16*1601-1)<Q(3,10)
# Simple uniform radial bound r^p<p/5: at r0=(p/5)^(1/p)<1.01
# use r0-1 >= log(p/5)/p and log(1601/5)>8*log 2.
assert Q(1,1601)+4*Q(101,100)**2/(Q(387,100)*8*Q(69,100)) < Q(1,5)
assert Q(9,1601)*Q(7,10) < Q(1,101)

# Rational upper bounds on logs via a range-reduced atanh series.
def log_small(x):
    z=(x-1)/(x+1)
    return 2*sum(z**(2*i+1)/(2*i+1) for i in range(6)) + 2*z**13/(13*(1-z*z))

l2_bound=log_small(Q(2))
def log_upper(x):
    x=Q(x)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if (1<<e)>x:
        e-=1
    return e*l2_bound+log_small(x/(1<<e))

def window(p):
    L=log_upper(8*p)
    upper=int(Q(25,9)*L*(L+Q(3,10)))
    lower=int(p*Q(693147,1000000)/(8*log_upper(Q(p,5))))+1
    return lower, upper

ps=list(s.primerange(1601,50000))
analytic, local, survivors=[], [], []
examples=[]
hist=Counter()
for p in ps:
    lo, hi=window(p)
    if lo>hi:
        analytic.append(p)
        continue
    mask=1
    cut=(1<<(hi+1))-1
    for m, deg, num in profile(p):
        # Modulo p the trace factors have even degree; the m=3 block
        # is the unique odd block, hence belongs to the nonmonic factor.
        if m==3 or deg>hi:
            continue
        for _ in range(num):
            mask=(mask | (mask<<deg)) & cut
    ds=[d for d in range(lo+(lo%2),hi+1,2) if mask>>d & 1]
    if not ds:
        local.append(p)
        if len(examples)<4:
            examples.append((p,(lo,hi),profile(p)))
    else:
        survivors.append(p)
        hist[len(ds)]+=1
print("primes examined:",len(ps),"analytic window empty:",len(analytic),
      "additional exclusions by ramified blocks:",len(local),"remaining:",len(survivors))
print("first p with empty analytic window:", next(iter(analytic),None))
print("first/last local exclusions:",local[:12],local[-12:])
print("examples (p, window, [(odd order, block degree, block count)]):",examples)
print("remaining range:",survivors[:5],survivors[-5:])
print("remaining with at most five possible degrees:",sum(n for k,n in hist.items() if k<=5))
```
