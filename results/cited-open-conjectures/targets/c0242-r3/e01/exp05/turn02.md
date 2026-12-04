```python
import math
import time
from collections import Counter
import sympy as sp
from sympy.polys.euclidtools import dup_resultant

# Hold the four offsets fixed, but allow BOTH the innermost radius and n
# to be unbounded. Set x=m-d0, y=m+d0+1. Relative to B0, the weight at
# offset j is (x falling j)/(y rising j).
X = sp.Symbol("X")
ZZ = sp.ZZ
start = time.monotonic()

def linear_mul(f, c):  # descending coefficients of (Y+c)*f
    return [f[0]] + [a+c*b for a,b in zip(f[1:],f)] + [c*f[-1]]

def add_scaled(f, g, scale):
    off = len(f)-len(g)
    for i, v in enumerate(g):
        f[off+i] += scale*v

def root_candidates(poly, low):
    if poly.degree() <= 0:
        return []
    out = {low} if poly.eval(low) == 0 else set()
    for (a,b), mult in poly.intervals(inf=low, eps=sp.Rational(1,2)):
        t = int(sp.ceiling(a))
        if t <= b and t >= low and poly.eval(t) == 0:
            out.add(t)
    return sorted(out)

def test(offsets, suffix):
    _, p, q, r, h = offsets
    signs = (1,-1,-1,1,1)

    def equations(x):
        fall = [1]
        for j in range(h):
            fall.append(fall[-1]*(x-j))
        f = suffix[0].copy()
        g = [0]*(h-p+2)
        for j,s in zip(offsets[1:],signs[1:]):
            add_scaled(f, suffix[j], s*fall[j])
            # w_j = j*(y-x-1+j); remove the common (x falling p),
            # which is strictly positive on the admissible domain x>=h.
            add_scaled(g, linear_mul(suffix[j],j-x-1),
                       s*j*(fall[j]//fall[p]))
        return f,g

    def resultant(x):
        f,g = equations(x)
        return int(dup_resultant(list(map(ZZ,f)),list(map(ZZ,g)),ZZ))

    # Total degrees h and h-p+1, hence deg_x Res_y <= h*(h-p+1).
    # Interpolate in T=x-h, using integral Newton coefficients.
    bound = h*(h-p+1)
    vals = [resultant(h+i) for i in range(bound+1)]
    newton = []
    fact = 1
    while vals:
        v, rem = divmod(vals[0],fact)
        assert rem == 0
        newton.append(v)
        vals = [b-a for a,b in zip(vals,vals[1:])]
        fact *= len(newton)
    while newton and not newton[-1]:
        newton.pop()
    if not newton:
        return None
    poly = [newton[-1]]
    for j in range(len(newton)-2,-1,-1):
        poly = linear_mul(poly,-j)
        poly[-1] += newton[j]
    t = bound+7
    value = 0
    for v in poly:
        value = value*t+v
    assert value == resultant(h+t)

    # Strip only inadmissible roots, where the cleared products degenerate.
    for t in range(-2*h,-0):
        while len(poly)>1:
            quotient = [poly[0]]
            for v in poly[1:-1]:
                quotient.append(v+t*quotient[-1])
            if poly[-1]+t*quotient[-1]:
                break
            poly = quotient
    R = sp.Poly.from_list(poly, X, domain=ZZ).primitive()[1]
    xs = [h+t for t in root_candidates(R,0)]
    points = []
    for x in xs:
        f,g = equations(x)
        G = sp.gcd(sp.Poly.from_list(f,X,domain=ZZ),
                   sp.Poly.from_list(g,X,domain=ZZ))
        for y in root_candidates(G,x+3):
            if (y-x)%2 != 1:
                continue
            d0 = (y-x-1)//2
            m = (x+y-1)//2
            ds = tuple(d0+j for j in offsets)
            V = [s*math.prod(range(x-j+1,x+1))*math.prod(range(y+j,y+h))
                 for j,s in zip(offsets,signs)]
            gcd = math.gcd(*V)
            V = [v//gcd for v in V]
            moments = [sum(v*d**k for d,v in zip(ds,V)) for k in (0,2,4)]
            assert ds[-1]<=m and moments[:2]==[0,0] and moments[2]>0
            points.append((2*m,ds,V,moments))
    if h == 6:
        print("width six: residual eliminant in T=x-6:",
              sp.factor(R.as_expr()), "admissible integer x:",xs,flush=True)
    return len(xs), points

for h in range(6,23,2):
    suffix = [None]*(h+1)
    suffix[h] = [1]
    for j in range(h-1,-1,-1):
        suffix[j] = linear_mul(suffix[j+1],j)
    stats = Counter()
    complete = True
    for p in range(1,h,2):
        for q in range(p+2,h,2):
            for r in range(q+1,h,2):
                if time.monotonic()-start > 210:
                    complete = False
                    break
                offsets = (0,p,q,r,h)
                result = test(offsets,suffix)
                stats["examined"] += 1
                if result is None:
                    print("identically zero eliminant",offsets,flush=True)
                    stats["unresolved"] += 1
                    continue
                count,points = result
                stats["integer x roots"] += count
                for point in points:
                    print("SIMULTANEOUS MOMENTS",point,flush=True)
                    stats["points"] += 1
                    stats["n>8192"] += point[0]>8192
            if not complete: break
        if not complete: break
    print("width",h,"complete",complete,dict(stats),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not complete: break
```
