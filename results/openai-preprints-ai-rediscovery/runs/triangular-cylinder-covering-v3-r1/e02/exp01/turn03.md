```python
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, isqrt
from functools import reduce

T = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def prim(v):
    v = list(map(Q,v))
    den = lcm(*(x.denominator for x in v))
    z = [int(x*den) for x in v]
    g = reduce(gcd,z)
    return tuple(x//g for x in z)
def cross(x,y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def interp(x,y,r):
    return tuple(a+r*(b-a) for a,b in zip(x,y))
def poly(h):
    X = [T[i] for i in range(4) if h[i]<=0]
    for i,j in combinations(range(4),2):
        if h[i]*h[j]<0:
            X.append(interp(T[i],T[j],Q(h[i],h[i]-h[j])))
    return X,T+[prim([dot(h,c) for c in zip(*T)])]
def widths(h,n):
    X,F = poly(h)
    H = [dot(x,n) for x in X]
    knots = sorted(set(H))
    V = [[dot(x,f) for x in X] for f in F]
    den = [dot(cross(f,n),cross(f,n)) for f in F]
    slabs = []
    for a,b in zip(knots,knots[1:]):
        chords = [(i,j) for i in range(len(X)) for j in range(len(X))
                  if H[i]<=a<b<=H[j]]
        lines = []
        for f,(v,d) in enumerate(zip(V,den)):
            if not d:
                continue
            def span(t):
                z = [v[i]+Q(t-H[i],H[j]-H[i])*(v[j]-v[i]) for i,j in chords]
                return max(z)-min(z)
            lines.append((span(a),span(b),d,f))
        slabs.append((b-a,lines))
    return slabs

def lower_area(lines):
    times = {Q(0),Q(1)}
    for (a,b,_),(c,d,_) in combinations(lines,2):
        if (a-c)*(b-d)<0:
            times.add((a-c)/((a-c)-(b-d)))
    times = sorted(times)
    area = Q(0)
    active = []
    for l,r in zip(times,times[1:]):
        m = (l+r)/2
        w,f = min(((1-m)*a+m*b,f) for a,b,f in lines)
        area += (r-l)*w
        if not active or f!=active[-1]:
            active.append(f)
    return area,active

def bounds(h,n):
    # Compute cost / sqrt(2) directly: each slope denominator is sqrt(2*d).
    k = 10**32
    lo = hi = Q(0)
    trace = []
    for dt,lines in widths(h,n):
        low,high = [],[]
        for a,b,d,f in lines:
            r = isqrt(2*d*k*k)
            low.append((a*k/(r+int(r*r!=2*d*k*k)),b*k/(r+int(r*r!=2*d*k*k)),f))
            high.append((a*k/r,b*k/r,f))
        w,active = lower_area(low)
        # a and b are Fractions, including zero.
        assert isinstance(w,Q)
        lo += dt*w
        hi += dt*lower_area(high)[0]
        trace.append(active)
    return lo,hi,trace

def vec(s):
    return prim(s.split())
def test(label,h,n1,n2):
    h,n1,n2 = map(vec,(h,n1,n2))
    parts = [bounds(h,n1),bounds(tuple(-x for x in h),n2)]
    lo,hi = (sum(x[j] for x in parts) for j in (0,1))
    print(label,"parts",*[round(float(x[0]),13) for x in parts],
          "excess",format(float(lo-1),".13g"),"interval length",format(float(hi-lo),".2g"),
          "sign",("ABOVE" if lo>1 else "BELOW" if hi<1 else "=1" if lo==hi else "indeterminate"),
          "trace",[x[2] for x in parts])
    return lo,hi

rows = [
("first","-1 -0.493437 0.00957 0.0095707","1 .000004 -.000004",".903760 .302670 .302670"),
("second","-1 -.5239211 .0085159 .0085174","1 .000005 -.000004",".916352 .283107 .283107"),
("third","-1 -.6049293 .0093817 .0093838","1 .000005 -.000004",".945585 .230075 .230075"),
("fourth","-1 -.765436 .0126054 .0126077","1 .000004 .000005",".983270 .128802 .128802"),
("fifth","-1 -.742687 .0080101 .0080145","1 .000006 -.000003",".979258 .143273 .143273"),
("small positive","-1 -.8946034 .8966655 .8968738","-1 -.000055 .000055",".999184 .028552 .028552"),
("control","-2 -2 1 1","1 0 0","1 2 2")]
for row in rows:
    test(*row)
    if row[0]!="control":
        test(row[0]+" axial",row[1],"1 0 0",row[3])
```
