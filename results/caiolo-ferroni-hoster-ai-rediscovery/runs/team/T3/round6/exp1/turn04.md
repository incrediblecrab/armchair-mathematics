```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, z, s = ring("z,s", ZZ)
q = z + 6

@cache
def gb(n, i):
    if i < 0 or i > n:
        return R.zero
    if i == 0 or i == n:
        return R.one
    return gb(n-1,i-1) + q**i*gb(n-1,i)

@cache
def flags(d, e, punct, mask):
    if mask == 0:
        return R.one
    r = mask.bit_length()
    lower = mask ^ (1 << (r-1))
    v = R.zero
    for i in range(max(0,r-e), min(r,d)+1):
        h = r-i
        through = gb(d-1,i-1) if punct else R.zero
        ways = (gb(d,i)-through)*flags(i,h,False,lower)
        if through and i != 1:
            ways += through*flags(i,h,True,lower)
        v += comb(e,h)*ways
    return v

def gamma(f):
    h = list(f)
    for bit in (1,2,4,8,16):
        for m in range(32):
            if bit & m:
                h[m] = h[m] - h[m ^ bit]
    return tuple(sum((h[31 ^ t] for t in range(16)
                      if not t & (t << 1) and t.bit_count() == i), R.zero)
                 for i in range(3))

delta = gamma([R.zero if m < 16 else flags(3,3,False,m^16)
               -(q*q+q+1)*flags(2,3,False,m^16)
               -3*flags(3,2,False,m^16) for m in range(32)])
assert delta == (-q**3, -22*q**3-15*q*(q+1), -28*q**3-48*q*(q+1)-12)

row = [gamma([flags(6,j,True,m) for m in range(32)]) for j in range(6)]
base = []
while row:
    base.append(row[0])
    row = [tuple(y-x for x,y in zip(v,w)) for v,w in zip(row,row[1:])]

W = []
for h in range(6):
    f = (120//factorial(h))*(1+s)**(5-h)
    for n in range(h):
        f *= 3-n+(q**3-n)*s
    W.append(f)
scale = 120*(1+s)**5
V = [tuple(sum(W[h]*base[h][i] for h in range(6)) for i in range(3))]
V.append(tuple(V[0][i]+q**6*W[3]*delta[i] for i in range(3)))

def eval_at(f, q0, s0):
    return sum(int(x)*(q0-6)**u*s0**d for (u,d),x in f.items())

# Candidate sharp bounds from the two endpoints at j=3; certify them
# below across the whole family rather than assuming these are extrema.
ratios, discs = [], []
for q0 in range(2,7):
    for e,v in enumerate(V):
        a,b,c = (eval_at(f,q0,0)//120 for f in v)
        ratios.append((Fraction(b*b,4*a*c),q0,e,(a,b,c)))
        discs.append((b*b-4*a*c,q0,e,(a,b,c)))
rho,qr,er,gr = min(ratios)
Dmin,qd,ed,gd = min(discs)
print("candidate sharp ratio, q, endpoint, gamma:",rho,qr,er,gr)
print("candidate sharp D, q, endpoint, gamma:",Dmin,qd,ed,gd)

def coeffs(f, q0):
    if q0 is None:
        return {key:int(x) for key,x in f.items()}
    a = {}
    for (u,d),x in f.items():
        a[d] = a.get(d,0) + int(x)*(q0-6)**u
    return a

def certify(fs):
    for q0 in (2,3,4,5,None):
        rows = [coeffs(f,q0) for f in fs]
        bad = [(i,key,x) for i,col in enumerate(rows)
               for key,x in col.items() if x<0]
        print("q =",q0 if q0 is not None else "6+z",
              "negative coefficients:",len(bad),
              "positive coefficients:",sum(x>0 for col in rows for x in col.values()),
              "first failure:",bad[:1])

print("Endpoint gamma coordinates")
certify([f for v in V for f in v])
ratio_ps, disc_ps = [], []
for e,g in ((0,0),(0,1),(1,1)):
    a,b,c = V[e]
    A,B,C = V[g]
    n = b*B
    h = 2*(a*C+c*A)
    ratio_ps.append(rho.denominator*n-rho.numerator*h)
    disc_ps.append(n-h-Dmin*scale**2)
print("Sharp normalized bound: diagonal and mixed pairings")
certify(ratio_ps)
print("Sharp absolute bound: diagonal and mixed pairings")
certify(disc_ps)
```
