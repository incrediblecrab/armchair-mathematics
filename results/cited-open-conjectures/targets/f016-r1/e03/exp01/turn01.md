```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp

# Class order: identity, nonidentity central, D-direction, shift-direction.
@cache
def fixed(n):
    u = []
    for i in range(3):
        length = max(0, (n-i)//3 + 1)
        u.append(int(i == 0) + 3*i*length + 9*length*(length-1)//2)
    x, y, z = u
    return (x**3 + y**3 + z**3 + 6*x*y*z, 1, x, x+y+z)

# Independent direct enumeration on the actual congruence lattice.
def rotate(x, j):
    a, b = x
    return ((a, b), (-b, a-b), (b-a, -a))[j % 3]

for n in range(4):
    T = [(a,b) for a,b in product(range(-n,n+1), repeat=2)
         if max(a+b, a-2*b, b-2*a) <= n]
    B = [v for v in product(T, repeat=3) if sum(a+b for a,b in v) % 3 == 0]
    for p,h,c in product(range(3), repeat=3):
        # Z^c S^p D^h sends coordinate i to i+p with phase c+h*i.
        count = sum(all(v[(i+p)%3] == rotate(v[i], c+h*i) for i in range(3))
                    for v in B)
        typ = 3 if p else 2 if h else 1 if c else 0
        assert count == fixed(n)[typ], (n,p,h,c,count,fixed(n))
print("Fixed counts independently verified for all 27 elements at n=0,1,2,3.")

v = sp.symbols("v")
det = [sp.Poly(p, v) for p in
       ((1-v)**7, (1-v)*(1+v+v**2)**3, (1-v)*(1-v**3)**2)]
det = [tuple(int(p.nth(i)) for i in range(8)) for p in det]
det.append(det[-1])

@cache
def result(s,k):
    traces = tuple(sum(row[i]*fixed(s*(k-3*i))[j]
                       for i in range(min(7,k//3)+1))
                   for j,row in enumerate(det))
    a,z,d,b = traces
    # Character types, respectively accounting for 1,2,6,2 irreducibles.
    terms = ((a+2*z+6*d+18*b,27), (a+2*z+6*d-9*b,27),
             (a+2*z-3*d,27), (a-z,9))
    assert all(x % y == 0 for x,y in terms)
    mult = tuple(x//y for x,y in terms)
    assert a == mult[0]+2*mult[1]+6*mult[2]+6*mult[3]
    return traces, mult

print("k=6, s=1,2,3: s, traces, multiplicities")
for s in (1,2,3):
    print(s, *result(s,6))
svar = sp.symbols("s")
poly6 = sp.factor(sp.interpolate([(s,result(s,6)[1][1]) for s in range(1,8)], svar))
print("k=6, kernel-D multiplicity polynomial:", poly6)

# For s=r+3h each fixed count is a polynomial in h of degree <=6:
# the three shell totals are quadratic, and only the identity cubes them.
# Hence seven forward differences give an exact binomial-basis certificate
# for all h>=0, not just for the sampled dilations. By Prop. 2.28, k<=20
# since 0 is an interior lattice point and the dimension is six.
cert = []
for r,k,j in product((1,2,3), range(21), range(4)):
    vals = [result(r+3*h,k)[1][j] for h in range(8)]
    coeff = []
    for order in range(7):
        coeff.append(vals[0])
        vals = [b-a for a,b in zip(vals, vals[1:])]
    assert vals == [0]
    assert sum(comb(12,i)*x for i,x in enumerate(coeff)) == result(r+36,k)[1][j]
    cert.extend((x,r,k,j,i) for i,x in enumerate(coeff))

print("All-degree Newton certificate: total, zeros, negatives, minimum")
print(len(cert), sum(x[0]==0 for x in cert), sum(x[0]<0 for x in cert), min(cert)[0])
print("Minimum by difference order:", [min(x[0] for x in cert if x[4]==i) for i in range(7)])
print("Minimum multiplicity for s=1 at each k=0,...,20:")
print([min(result(1,k)[1]) for k in range(21)])
if any(x[0]<0 for x in cert):
    print("Negative Newton entries (not necessarily negative multiplicities):",
          sorted(x for x in cert if x[0]<0)[:12])
```
