```python
from collections import Counter, defaultdict
from itertools import combinations

def mul(a, b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length() - 1)
        b ^= j
    return v

# Independent k=1 census, without assuming the reciprocal parametrization.
# Use stride 8: the product of two 4-by-4 masks has no overlapping columns.
def pack(c):
    return sum(v << (8*i) for i, v in enumerate(c))

def reverse(c):
    return tuple(int(f"{v:04b}"[::-1], 2) for v in reversed(c))

groups = defaultdict(list)
for h in range(1 << 16):
    c = tuple((h >> (4*i)) & 15 for i in range(4))
    if all(c) and c[0] | c[1] | c[2] | c[3] == 15:
        p = pack(c)
        groups[mul(p, pack(reverse(c)))].append((c, p))

odd = sum(1 << (8*i+j) for i in range(7) for j in range(7) if (i|j)&1)
counts = Counter()
for group in groups.values():
    for (a, p), (b, q) in combinations(group, 2):
        counts["ordered unequal homometric mod 2"] += 2
        if not mul(p, q) & odd:
            counts["also square"] += 2
print("k=1 full outer masks", sum(map(len, groups.values())),
      "autocorrelation classes", len(groups), dict(counts))

# Check the k-independent cancellation in the rational function field in Z.
# P=K[-1], R=K[7]=g^2 P*. A suffix s means coefficientwise Z-inversion.
import sympy as sp
Z,g,P,Ps,t0,t1,t0s,t1s,a,b,c = sp.symbols(
    "Z g P Ps t0 t1 t0s t1s a b c", nonzero=True)
R, Rs = g**2 * Ps, P/g**2
Mneg11, M11s = (t1s*Rs)**2/Z, Z*(t0*P)**2
M5, Mneg5s = (t1s*Ps)**2/Z, Z*(t0*R)**2
print("four-apex minor", sp.cancel(Mneg11*Mneg5s - M11s*M5))
# Signs below are taken modulo 2 after clearing Laurent units.
edge = Z*g**4/P**2 * (a**2*Mneg11+c**2*M11s)
res = sp.Poly(sp.cancel(edge-(a*t1s+Z*g**2*c*t0)**2),
              Z,g,a,c,t0,t1s,modulus=2)
print("extreme-column square remainder", res.as_expr())

# Directly audit the four-apex control from turn 7 in every normal class.
from math import gcd
A, B = (1,3,5,15), (5,15,4,12)
mask = int("100041000a1aa47251308009240050", 16)
mid = [(x,z) for x in range(-11,12,2) if x != 1
             for z in range(-11,12,2) if z != 1]
S = sorted({(y*(-5+3*i),y,y*(-5+3*j))
            for y,cols in ((-1,A),(1,B)) for i,h in enumerate(cols)
            for j in range(4) if h>>j&1}
           | {(-1,2,-1)}
           | {(x,0,z) for i,(x,z) in enumerate(mid) if mask>>i&1})

def primitive(v):
    d = gcd(*v)
    if not d:
        return None
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])

def m(u):
    return len({a*u[0]+b*u[1]+c*u[2] for a,b,c in S})

D = {primitive(tuple(b-a for a,b in zip(p,q))) for p,q in combinations(S,2)}
# p -> p cross d has exactly the occupied d-lines as its fibers.
one = Counter(len({cross(p,d) for p in S}) for d in D)
planes = {primitive(cross(a,b)) for a,b in combinations(D,2)}
assert None not in planes
two = Counter(map(m, planes))
for label,h in (("one secant direction",one),("two or more",two)):
    print(label, "classes", sum(h.values()), "odd", sum(v for n,v in h.items() if n%2),
          "min/max levels", (min(h),max(h)))
print("generic",len(S),"explicit control m(257,12,1)",m((257,12,1)))
```
