```python
from math import gcd, isqrt, prod
from fractions import Fraction
from functools import lru_cache
from sympy import factorint

S = (0, 1, 2, 5, 7, 15, 26, 40)
p = 17
sq = {i*i % p for i in range(1, p)}
for c in (1, 3):
    disks = [x for x in range(p)
             if all((x+i) % p == 0 or c*(x+i) % p in sq for i in S)]
    print("finite translates, character multiplier", c, disks)
print("benchmark roots", [isqrt(1+24*i) for i in S])
print("benchmark y residues", sorted({s*prod(isqrt(1+24*i) for i in S)
                                      * pow(24, -4, p) % p for s in (-1, 1)}))

# Odd monic model X=L/x, Y=L^3*y/x^4. Roots E_i=-L/i.
L = prod(S[1:])
E = tuple(-L//i for i in S[1:])
bad = sorted({2} | {int(p) for j in range(7) for i in range(j)
                     for p in factorint(abs(E[j]-E[i]))})
G = [-1] + bad
print("L, roots, squareclass generators", L, E, G)
def basis_add(B, v):
    while v:
        k = v.bit_length()-1
        if k not in B:
            B[k] = v
            return
        v ^= B[k]
def branch(j):
    return tuple(ej-e if i != j else prod(ej-t for t in E if t != ej)
                 for ej in [E[j]] for i,e in enumerate(E))
T = [branch(j) for j in range(7)]

@lru_cache(maxsize=400000)
def loc(a, p):
    assert a
    if not p:
        return int(a < 0)
    v = 0
    while a % p == 0:
        a //= p
        v ^= 1
    if p == 2:
        u = a % 8
        return v | (((u-1)//2 % 2) << 1) | (((u*u-1)//8 % 2) << 2)
    return v | (int(pow(a % p, (p-1)//2, p) != 1) << 1)

def hil(a,b,p):
    if not p:
        return a & b
    v,w = a&1,b&1
    if p == 2:
        return ((a>>1)&(b>>1)&1) ^ (v*(b>>2)) ^ (w*(a>>2))
    return (v*w*((p-1)//2 % 2)) ^ (v*(b>>1)) ^ (w*(a>>1))

# Split odd-degree 2-descent: seven squareclasses with trivial product.
# Each genuine local Jacobian image gives a necessary Hilbert-orthogonality
# equation, even if the sampled images do not generate the full local image.
constraints = {}
for p in [0]+bad:
    images = {tuple(loc(a,p) for a in t) for t in T}
    def sample(X):
        d = tuple(X-e for e in E)
        if 0 in d:
            return
        z = tuple(loc(a,p) for a in d)
        parity = 0
        for a in z:
            parity ^= a
        if parity == 0:
            images.add(z)
    if not p:
        for e in E:
            sample(e+1)
    else:
        def vp(a):
            k = 0
            while a % p == 0:
                a //= p
                k += 1
            return k
        depth = max(vp(E[j]-E[i]) for j in range(7) for i in range(j))
        units = [1,3,5,7] if p == 2 else range(1,p)
        for e in E:
            for k in range(depth + (6 if p == 2 else 3)):
                for u in units:
                    sample(e+p**k*u)
        if p == 2:
            for k in range(1,5):
                for u in units:
                    # X=u/2^k; multiply differences by 2^(2k).
                    d = tuple((u-(e<<k))<<k for e in E)
                    z = tuple(loc(a,p) for a in d)
                    from functools import reduce
                    from operator import xor
                    if reduce(xor,z) == 0:
                        images.add(z)
    local_span = {}
    g = [loc(a,p) for a in G]
    for z in images:
        basis_add(local_span, sum(v<<(3*j) for j,v in enumerate(z)))
        row = sum(hil(t,z[i]^z[6],p) << (i*len(G)+j)
                  for i in range(6) for j,t in enumerate(g))
        basis_add(constraints,row)
    print("place, local dimension / expected, cumulative constraints",
          p or "real", len(local_span), (3 if not p else 9 if p == 2 else 6),
          len(constraints))
print("descent rank upper bound", 6*len(G)-len(constraints)-6)

# Independent search for extra nonbranch rational points on the genus-three
# curve (not necessarily eight-hit progressions). The homogeneous product
# must be an integer square. Include negative numerators and both signs of y.
H, Bmax = 3000, 500
mods = (17,19,23,29,31,37,41)
tables = {}
for m in mods:
    qr = {j*j % m for j in range(m)}
    tables[m] = [[prod((a+i*b) % m for i in S) % m in qr
                  for a in range(m)] for b in range(m)]
points = []
for b in range(1,Bmax+1):
    filters = [(m,tables[m][b%m]) for m in mods]
    for a in range(-H,H+1):
        if not all(t[a%m] for m,t in filters) or gcd(a,b) != 1:
            continue
        n = prod(a+i*b for i in S)
        if n > 0 and isqrt(n)**2 == n:
            points.append((a,b,isqrt(n)))
print("nonbranch points (a,b,|y|*b^4), |a|<=3000, 1<=b<=500:", points)

def global_code(vals):
    bits = 0
    for i, t in enumerate(vals[:6]):
        t = Fraction(t)
        n = t.numerator*t.denominator
        bits |= int(n<0) << (i*len(G))
        n = abs(n)
        for j,p in enumerate(bad,1):
            while n%p == 0:
                n //= p
                bits ^= 1 << (i*len(G)+j)
        assert isqrt(n)**2 == n
    return bits
lower = {}
for t in T:
    basis_add(lower,global_code(t))
print("rational torsion Kummer dimension", len(lower))
for label,X in [("original infinity",Fraction(0))]+[
        ((a,b),Fraction(L*b,a)) for a,b,_ in points]:
    old = len(lower)
    basis_add(lower,global_code(tuple(X-e for e in E)))
    if len(lower)>old:
        print("independent Kummer generator",label)
print("rank lower bound from squareclasses",len(lower)-6)
```
