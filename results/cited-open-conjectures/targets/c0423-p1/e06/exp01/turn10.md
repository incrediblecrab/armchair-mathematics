```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod
from sympy import isprime, primerange
from sympy.ntheory.modular import crt

# Test whether the obstruction to every bounded plane extends even to
# normals that fail the sign-vector condition, with a positive P witness.
B = 500
qs = list(primerange(3, B+1))
L = 8*prod(q for q in qs if q != 13)
K, F = 0, 1
while F <= 10**6*L:
    K, F = K+1, 13*F

normals = [(a, sum(x*x for x in a))
           for a in combinations_with_replacement(range(isqrt(B)+1), 3)
           if gcd(*a) == 1 and sum(x*x for x in a) <= B]
assert len(normals) == 958

# At an odd prime dividing a primitive normal's squared length, the
# nonzero norms on its perpendicular plane are negative squares.
for q in (5, 7):
    vec = list(product(range(q), repeat=3))
    sq = {(-x*x) % q for x in range(q)}
    isotropic = [a for a in vec if any(a) and sum(x*x for x in a) % q == 0]
    for a in isotropic:
        vals = {sum(x*x for x in b) % q for b in vec
                if sum(x*y for x,y in zip(a,b)) % q == 0}
        assert vals == sq
    print("q, nonzero isotropic normals, norms on each perpendicular plane:",
          q, len(isotropic), sorted(sq))

def progression_prime(h):
    mods = [8] + [q for q in qs if q != 13]
    residues = [7] + [
        pow(h, -1, 5) if q == 5 else
        1 if q == 7 and h == 1 else q-1
        for q in mods[1:]]
    r, mod = map(int, crt(mods, residues))
    assert mod == L
    z = ((r-1)*pow(F,-1,L)) % L
    for j in range(10**6):
        p = 1 + F*(z+j*L)
        if not isprime(p):  # screening only; prove every accepted p below
            continue
        for base in range(2, 150):
            if pow(base,p-1,p) == 1 and gcd(pow(base,(p-1)//13,p)-1,p) == 1:
                assert (p-1)%F == 0 and F*F > p
                return j,p,base
    raise AssertionError(("no certified prime",h))

def positive(h,p):
    m = h*p
    n = (m-1)//10
    for w in range(1,100001,2):
        ell = 2*m-25*w*w
        if not isprime(ell):
            continue
        for base in range(2,150):
            r = pow(base,(ell-1)//4,ell)
            if (r*r+1)%ell:
                continue
            a,b = ell,min(r,ell-r)
            while b*b > ell:
                a,b = b,a%b
            c = isqrt(ell-b*b)
            if b*b+c*c != ell:
                continue
            u,v = (b,c) if b%2 else (c,b)
            u = u if u%5 == 1 else -u
            v = v if v%5 == 1 else -v
            X,Y,Z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
            assert u*u+v*v+25*w*w == 20*n+2
            assert X*(5*X+1)+Y*(5*Y+1)//2+Z*(5*Z+1)//2 == n
            return w,base
    raise AssertionError(("no positive certificate in slice range",h))

print("B, K, digits(L):",B,K,len(str(L)))
for h in (1,3,7,21):
    j,p,prime_base = progression_prime(h)
    m = h*p
    n,rem = divmod(m-1,10)
    assert not rem and gcd(m,21)==h and n%3 in (1,2) and n%7 in (0,1,2,5)
    exceptions = {5,7} if h==1 else {5}
    # p=7 mod 8, so (-1/p)=-1 and (2/p)=1. Direct Euler
    # criteria check all other possible prime factors of a.a.
    assert p%8 == 7 and all(pow(q,(p-1)//2,p)==1 for q in qs if q not in exceptions)
    reasons = Counter()
    for a,d in normals:
        if d%5 == 0:
            assert 2*m%5 not in {(-x*x)%5 for x in range(5)}
            reasons["mod 5"] += 1
        elif h == 1 and d%7 == 0:
            assert 2*m%7 not in {(-x*x)%7 for x in range(7)}
            reasons["mod 7"] += 1
        else:
            # The plane has discriminant -d up to a square. Modulo p
            # it is anisotropic; a represented multiple of p would
            # have to be a multiple of p^2, whereas v_p(2hp)=1.
            assert p > B and gcd(d,prod(exceptions))==1
            reasons["anisotropic at p"] += 1
    w,root_base = positive(h,p)
    print("h, CRT index j, primality witness, digits(n), verified slice w,",
          "Cornacchia root base, exclusions among ALL 958 normals:",
          h,j,prime_base,len(str(n)),w,root_base,dict(reasons))
```
