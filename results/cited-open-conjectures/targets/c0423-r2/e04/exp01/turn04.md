```python
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from sympy import factorint, isprime, primerange, sqrt_mod
from sympy.ntheory.modular import crt

@lru_cache(None)
def certified_prime(n):
    if n < 2**64:
        return bool(isprime(n))  # deterministic in this range
    if not isprime(n):
        return False
    F = {int(q): int(e) for q,e in factorint(n-1).items()}
    assert prod(q**e for q,e in F.items()) == n-1
    for q in F:
        assert certified_prime(q)
        a = 2
        while gcd(pow(a,(n-1)//q,n)-1,n) != 1:
            a += 1
        assert pow(a,n-1,n) == 1
    return True  # Pocklington with the entire n-1 factored

def rejected(n):
    d = n-1
    s = (d & -d).bit_length()-1
    d >>= s
    for a in range(2,101):
        x = pow(a,d,n)
        if x in (1,n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return True  # explicit strong compositeness witness
    return False

def value(x,y,z):
    return x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2

def certificate(t,w,F):
    u,v = 1,0
    for q,e in F.items():
        assert certified_prime(q)
        if q % 4 == 3:
            assert e%2 == 0
            d = q**(e//2)
            u,v = d*u,d*v
            continue
        if q == 2:
            a,b = 1,1
        else:
            h,a = q,int(sqrt_mod(-1,q))
            while a*a > q:
                h,a = a,h%a
            b = isqrt(q-a*a)
            assert a*a+b*b == q
        for _ in range(e):
            u,v = u*a-v*b,u*b+v*a
    if u%2 == 0:
        u,v = v,u
    if u%5 != 1:
        u = -u
    if v%5 != 1:
        v = -v
    x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
    assert u*u+v*v+25*w*w == t == 20*value(x,y,z)+2
    return (x,y,z)

def least_slice(t,Q):
    # Sieve consecutive blocks; stop only at a constructive representation.
    W = isqrt(t)//5
    B = 128
    blockers = []
    for L in range(0,W+1,B):
        H = min(W+1,L+B)
        block = [0]*(H-L)
        for q in Q:
            r = pow(5,-1,q)
            for root in (r,q-r):
                for w in range(L+(root-L)%q,H,q):
                    if block[w-L]:
                        continue
                    v = t-25*w*w
                    assert v%q == 0
                    e = 0
                    while v%q == 0:
                        v //= q
                        e += 1
                    if e%2:
                        block[w-L] = q
        for w in range(L,H):
            q = block[w-L]
            if not q:
                m = t-25*w*w
                F = {int(r):int(e) for r,e in factorint(m).items()}
                assert prod(r**e for r,e in F.items()) == m
                q = min((r for r,e in F.items() if r%4 == 3 and e%2), default=0)
                if not q:
                    xyz = certificate(t,w,F)
                    dsum = prod(e+1 for r,e in F.items() if r%4 == 1)
                    assert len(blockers) == w
                    return w,xyz,dsum
            assert certified_prime(q) and q%4 == 3
            v,e = t-25*w*w,0
            while v%q == 0:
                v,e = v//q,e+1
            assert e%2
            blockers.append(q)
    print("OMISSION", (t-2)//20, blockers, flush=True)
    return None

for Y in (q for q in primerange(79,200) if q%4 == 3):
    Q = [q for q in primerange(3,Y+1) if q%4 == 3]
    a,M = map(int,crt([40]+Q,[31]+[(q+1)//2 for q in Q]))
    lo = max(Y,10_000_001)
    p = a+((lo-a)//M+1)*M
    k = 0
    while not isprime(p):
        assert rejected(p)
        k,p = k+1,p+M
    assert certified_prime(p) and p%40 == 31 and all(2*p%q == 1 for q in Q)
    ans = least_slice(2*p,Q)
    print("EXACT_PREFIX", dict(Y=Y, p=p, skipped=k, density=str(prod(
        Fraction(q-1,q+1) for q in Q)), least_w_xyz_divsum=ans), flush=True)
    if ans is None:
        break
```
