```python
from fractions import Fraction
from math import gcd, isqrt
import numpy as np
from sympy import divisors, factorint, primerange

# Target the large central-value ratio required for equality. At an
# unramified prime p, the local factor of L(E_D,1)/L(chi_D,1)^2 is
# (p-e)^2 / (p*(p+1-a_p*e)), where e=chi_D(p). This selects candidates;
# it is not an upper bound on the L-value.
starts = (10_000_000, 100_100_000, 1_000_000_000)
width = 2_000_000
filters = []
for p in primerange(7, 48):
    ap = p-sum((y*y+x*y+y-x**3-x*x+3*x-1) % p == 0
               for x in range(p) for y in range(p))
    e = max((-1, 1), key=lambda v: Fraction((p-v)**2, p*(p+1-ap*v)))
    accept = np.array([pow((-4*(20*n+2)) % p, (p-1)//2, p) == e % p
                       for n in range(p)])
    filters.append((p, e, accept))
print("unramified maximizing signs:", [(p,e) for p,e,_ in filters], flush=True)

# Factor every t-w^2 in one polynomial sieve. After processing primes up
# through sqrt(t), a surviving cofactor is either 1 or a single prime.
prime_data = []
for p in primerange(3, isqrt(20*(max(starts)+width)+2)+1):
    q = p-1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    c = 0
    if s > 1:
        z = 2
        while pow(z, (p-1)//2, p) == 1:
            z += 1
        c = pow(z, q, p)
    prime_data.append((p, q, s, c))

def sqrt_mod(a, p, q, s, c):
    if not a:
        return 0
    if s == 1:
        x = pow(a, (p+1)//4, p)
        return x if x*x % p == a else None
    b = pow(a, q, p)
    x = pow(a, (q+1)//2, p)
    while b != 1:
        v = b
        for i in range(1, s):
            v = v*v % p
            if v == 1:
                break
        else:
            return None
        g = pow(c, 1 << (s-i-1), p)
        x = x*g % p
        c = g*g % p
        b = b*c % p
        s = i
    return x

def counts(t):
    L = isqrt(t)
    rem = [(t-w*w) if w % 2 else (t-w*w)//2 for w in range(L+1)]
    r2 = [4]*(L+1)
    for p,q,s,c in prime_data:
        if p > L:
            break
        r = sqrt_mod(t % p, p, q, s, c)
        if r is None:
            continue
        for root in ((0,) if r == 0 else (r,p-r)):
            for w in range(root, L+1, p):
                if not r2[w]:
                    continue
                m = rem[w]//p
                e = 1
                while m % p == 0:
                    m //= p
                    e += 1
                rem[w] = m
                if p % 4 == 1:
                    r2[w] *= e+1
                elif e % 2:
                    r2[w] = 0
    for w,m in enumerate(rem):
        if r2[w] and m != 1:
            r2[w] *= 2 if m % 4 == 1 else 0
    R = 2*sum(r2)-r2[0]
    f = 2*sum(r2[::5])-r2[0]
    g, rem = divmod(R-f, 4)
    H, rem2 = divmod(R, 12)
    d = f-g
    assert H > 0 and not (rem or rem2) and -3*H <= d <= 2*H
    assert 5*f == 12*H+4*d
    return f,g,H,d

def blockers(t):
    cert = []
    for w in range(isqrt(t)//5+1):
        p,e = next((p,e) for p,e in factorint(t-25*w*w).items()
                   if p%4 == 3 and e%2)
        cert.append((w,p,e))
    return cert

assert counts(22) == (0,6,2,-6) and blockers(22) == [(0,11,1)]
assert counts(11782) == (32,100,36,-68)
best = None
for lo in starts:
    ns = np.arange(lo+1+(1-(lo+1))%3, lo+width+1, 3, dtype=np.int64)
    for p,e,accept in filters:
        ns = ns[accept[ns % p]]
    stats = []
    composite = 0
    for n0 in ns:
        n = int(n0)
        m = 10*n+1
        fac = factorint(m)
        if max(fac.values()) != 1:
            continue
        composite += int(len(fac) > 1)
        t = 2*m
        f,g,H,d = counts(t)
        S = Fraction(-d,3*H)
        if d*d == 9*H*H:
            print("EQUALITY with complete certificate:", n,t,blockers(t),flush=True)
        stats.append((S,-n,f,g,H,d))
    if stats:
        win = max(stats)
        extreme = max(stats,key=lambda r:(abs(r[0]),r[1]))
        best = win if best is None else max(best,win)
        print("interval (lo,hi], sign-selected, squarefree, composite m, negative d:",
              lo,lo+width,len(ns),len(stats),composite,sum(r[0]>0 for r in stats))
        print("maximum signed (S,-n,rf,rg,h,d):",win)
        print("maximum absolute (S,-n,rf,rg,h,d):",extreme,flush=True)

# Verify the closest target without relying on the three-square class-number
# formula: enumerate all reduced primitive forms [A,2b,C] of discriminant -4t.
if best is not None:
    S, negn, f, g, H, d = best
    n = -negn
    t = 20*n+2
    h0 = 0
    for b in range(isqrt(t//3)+1):
        prod = t+b*b
        for A in divisors(prod):
            if A*A > prod:
                break
            if 2*b <= A:
                C = prod//A
                assert gcd(A,2*b,C) == 1
                h0 += 1 if b == 0 or 2*b == A or A == C else 2
    assert h0 == H
    print("closest target: n,t,factorization of m,h,Z_t=d^2,9h^2:",
          n,t,factorint(t//2),h0,d*d,9*h0*h0,flush=True)
    if f:
        def witness():
            for w in range(isqrt(t)//5+1):
                k = t-25*w*w
                for u0 in range(1,isqrt(k)+1,2):
                    if u0 % 5 not in (1,4):
                        continue
                    v0 = isqrt(k-u0*u0)
                    if u0*u0+v0*v0 != k:
                        continue
                    u = u0 if u0 % 5 == 1 else -u0
                    v = v0 if v0 % 5 == 1 else -v0
                    x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
                    assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
                    return w,x,y,z
            raise AssertionError("positive count but no witness")
        print("least successful w and original P witness (w,x,y,z):",witness())
```
