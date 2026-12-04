```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd

r = F(47, 15)
a, b = F(437, 430), F(117, 215)
c, d = F(11, 10), F(13, 60)
h = lambda u: a + b*u
l = lambda u: -c + d*u
w = lambda u: h(u) - l(u)
assert a*c == 1 + b*d
zH, zL = -d/c, b/a
cap = (8*c+a)/(4*d-b)
tanL = r*c/((r-1)*d)
print("half-time abscissa cap, lower tangency, required rail means:",
      cap, tanL, zH, zL)

# The prompt omits the fixed left vertices. Recover candidate original
# four-state spectral completions exactly rather than assume a left cutoff.
# For A=B=1, the measures p*w on the two rails have masses c,a and
# respective abscissa means zH,zL. Only normalization remains to check.
def pairs(xs, z, mass):
    for x in xs:
        if x >= z:
            break
        for y in xs:
            if y <= z:
                continue
            p = mass*(y-z)/((y-x)*w(x))
            q = mass*(z-x)/((y-x)*w(y))
            if p+q < 1:
                yield p+q, (x, y, p, q)

def height(x):
    return max(abs(x.numerator), x.denominator)

def spectrum(X):
    lo, hi = F(0), None
    for (u,v),(s,t) in combinations(X, 2):
        k, f = 1+u*s+v*t, u*s+r*v*t
        if k > 0:
            lo = max(lo, f/k)
        elif k < 0:
            hi = f/k if hi is None else min(hi, f/k)
        elif f > 0:
            return None
    return (lo, hi) if hi is None or lo <= hi else None

for H in (32, 64, 128, 192):
    xs = sorted(F(n,q) for q in range(1,H+1) for n in range(-H,H+1)
                if gcd(n,q)==1 and -7*q < n < 31*q)
    upper = [x for x in xs if w(x)>0 and r*h(x)>=b*x and height(h(x))<=H]
    lower = [x for x in xs if w(x)>0 and x<=tanL and height(l(x))<=H]
    up = {}
    for total, data in pairs(upper,zH,c):
        up.setdefault(1-total, []).append(data)
    found = []
    for total, (s,t,p2,p3) in pairs(lower,zL,a):
        for x,y,p0,p1 in up.get(total,()):
            X = ((x,h(x)),(y,h(y)),(s,l(s)),(t,l(t)))
            p = (p0,p1,p2,p3)
            iv = spectrum(X)
            if iv is None:
                continue
            assert tuple(sum(pi*f(u,v) for pi,(u,v) in zip(p,X))
                         for f in (lambda u,v:1,lambda u,v:u,lambda u,v:v,
                                   lambda u,v:u*v,lambda u,v:u*u,lambda u,v:v*v)
                         ) == (1,0,0,0,1,1)
            score = (max(height(k) for row in X for k in row),
                     sum(height(k) for row in X for k in row))
            found.append((score,X,p,iv))
    print("height", H, "feasible exact four-state completions", len(found))
    if found:
        for _,X,p,iv in sorted(found)[:8]:
            print("sites", [(str(u),str(v)) for u,v in X],
                  "masses", list(map(str,p)), "fourth-rate interval", tuple(map(str,iv)))
        break
```
