```python
from math import comb, prod
from time import monotonic
import numpy as np
from sympy import ZZ, Poly, symbols, isprime, primerange
from sympy.polys.galoistools import gf_pow_mod, gf_gcd, gf_add, gf_sub, gf_factor

# Extend the ell=11 search. Sieve by the necessary character signature
# using quadratic reciprocity, then test the signed Frobenius profile.
x = symbols("x")
F = {r: [(-1)**k * comb(r,k) * comb(2*r-2*k,r) for k in range(r//2+1)]
     for r in range(2,11)}
P = {r: Poly.from_list(f,x,domain=ZZ) for r,f in F.items()}
bad = prod(abs(int(P[r].discriminant() *
                   prod(P[r].resultant(P[s]) for s in range(2,r))))
           for r in F)
assert bad

residues = []
for sign in (1,-1):
    w, rs = 8, [1 if sign == 1 else 7]
    for q in (3,5,7,11,13,17,19):
        chi = (-1 if q == 11 else 1) * sign**((q-1)//2)
        good = [k for k in range(1,q) if pow(k,(q-1)//2,q) == chi % q]
        wi = pow(w,-1,q)
        rs = [a+w*((k-a)*wi % q) for a in rs for k in good]
        w *= q
    residues.extend(rs)
rs = np.array(sorted(residues), dtype=np.int64)
assert w == 38798760 and len(rs) == 25920

def sqrt_at_prime(a,p):
    if p % 4 == 3:
        return pow(a,(p+1)//4,p)
    q = p-1
    s = (q & -q).bit_length()-1
    q >>= s
    c, t, z = pow(11,q,p), pow(a,q,p), pow(a,(q+1)//2,p)
    while t != 1:
        v, i = t, 0
        while v != 1:
            v, i = v*v % p, i+1
        assert i < s
        b = pow(c,1 << (s-i-1),p)
        c = b*b % p
        z, t, s = z*b % p, t*c % p, i
    return z

def cubic_test(r,p,bits):
    lead,u,v,w0 = F[r]
    inv = -pow(lead,-1,p)
    A,B,C = w0*inv % p, v*inv % p, u*inv % p  # x^3 = A+B*x+C*x^2
    D,E,G = A*C % p, (A+B*C) % p, (B+C*C) % p
    a,b,c = 0,1,0
    for bit in bits:
        t, z = 2*b*c, c*c
        a,b,c = ((a*a+A*t+D*z) % p, (2*a*b+B*t+E*z) % p,
                 (2*a*c+b*b+C*t+G*z) % p)
        if bit == '1':
            a,b,c = A*c % p, (a+B*c) % p, (b+C*c) % p
    if r == 6:
        # x^m is a nonconstant involution. This forces complete splitting;
        # the nonsquare root product then forces one negative, not three.
        t, z = 2*b*c, c*c
        return ((b or c) and (a*a+A*t+D*z) % p == 1
                and (2*a*b+B*t+E*z) % p == 0
                and (2*a*c+b*b+C*t+G*z) % p == 0)
    # Necessary test for row 7. Check the entire profile before reporting.
    g = [c,b,(a-1) % p]
    while g and not g[0]:
        g.pop(0)
    return len(gf_gcd([v % p for v in F[r]], g,p,ZZ)) == 2

def exact_row(r,p):
    f = [a % p for a in F[r]]
    d, j = r//2, max(0,r-5)
    t = gf_pow_mod([1,0],(p-1)//2,f,p,ZZ)
    if len(gf_gcd(f,gf_sub(t,[1],p,ZZ),p,ZZ))-1 != d-j:
        return False
    if j:
        D = j & -j
        if D > 1:
            t = gf_pow_mod([1,0],(p**D-1)//2,f,p,ZZ)
        if len(gf_gcd(f,gf_add(t,[1],p,ZZ),p,ZZ))-1 != j:
            return False
    return True

def candidates(base):
    ps = base + rs
    ok = ps > max(base,5000000)
    for q in primerange(23,200):
        ok &= ps % q != 0
    return (p for p in map(int,ps[ok]) if isprime(p))

def search():
    start = monotonic()
    counts = [0]*7
    deepest = []
    for block in range(310):
        for p in candidates(block*w):
            if bad % p == 0:
                continue
            counts[0] += 1
            m = (p-1)//2
            # The denominators 35,63 and the products of the two roots
            # are squares by the character sieve.
            if pow((15+2*sqrt_at_prime(30,p)) % p,m,p) != 1:
                continue
            if pow((35+2*sqrt_at_prime(70,p)) % p,m,p) != 1:
                continue
            counts[1] += 1
            bits = bin(m)[3:]
            if not cubic_test(6,p,bits):
                continue
            counts[2] += 1
            if not cubic_test(7,p,bits):
                continue
            counts[3] += 1
            if not exact_row(8,p):
                continue
            counts[4] += 1
            if not exact_row(9,p):
                continue
            counts[5] += 1
            if len(deepest) < 4:
                deepest.append(p)
            if not exact_row(10,p):
                continue
            assert all(exact_row(r,p) for r in F)
            counts[6] += 1
            hits = {}
            for r,f in F.items():
                _, factors = gf_factor([a % p for a in f],p,ZZ)
                roots = [int(-g[1] % p) for g,e in factors if len(g)==2]
                nr = sorted(c for c in roots if pow(c,m,p)==p-1)
                if nr:
                    hits[r] = nr
            union = set().union(*map(set,hits.values()))
            assert sum(map(len,hits.values())) == len(union) == 9
            print("ell=11 exact prefix realization: p, hits, (I,E,S) =",
                  p,hits,(9,0,m-9),flush=True)
            print("searched (5000000,p]; stage counts",counts,flush=True)
            return
        if block == 0 or (block+1) % 25 == 0:
            print("complete through", (block+1)*w, "stage counts",counts,flush=True)
        if monotonic()-start > 215:
            break
    print("ell=11 completed interval (5000000,", (block+1)*w,
          "]; signature, through rows 5,6,7(necessary),8,9,10:",
          counts,"first near matches:",deepest,flush=True)

search()
```
