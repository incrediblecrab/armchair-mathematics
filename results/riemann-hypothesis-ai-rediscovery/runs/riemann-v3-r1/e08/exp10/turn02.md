```python
from math import factorial
from functools import lru_cache
from mpmath import iv

iv.dps = 25
N, M = 12, 6
# |(s)_12| < 30^12 throughout the box. Periodic Bernoulli bound:
# sup |B_12({x})|/12! <= 4/(2*pi)^12 < 4/6^12.
# Integrating the remainder costs X^(1-Re(s)-12)/(Re(s)+11)
# <= 1/(12^10 * 3 * 10), since X=N+a >= 12.
assert 4 * 5**12 * 1024 < 12**10 * 3 * 10
err = iv.mpf(1)/1024
gap = iv.mpf(1)/64
B = [(1,6),(-1,30),(1,42),(-1,30),(5,66),(-691,2730)]
coef = [iv.mpf(b)/(d*factorial(2*j)) for j,(b,d) in enumerate(B,1)]

@lru_cache(maxsize=4096)
def xs(al, ah):
    a = iv.mpf([al,ah])
    return N+a, [iv.log(k+a) for k in range(N+1)]

def label(p,q):
    # All endpoints and all midpoints used below are exact dyadic floats.
    (xl,xh),(yl,yh),(al,ah) = [sorted(t) for t in zip(p,q)]
    s = iv.mpc([xl,xh],[yl,yh])
    X,logs = xs(al,ah)
    v = sum(iv.exp(-s*l) for l in logs[:-1])
    h = iv.mpc(coef[-1])
    for j in range(M-1,0,-1):
        h = h*((s+(2*j-1))*(s+2*j)/(X*X)) + coef[j-1]
    v += iv.exp(-s*logs[-1]) * ((1/(s-1))*X + iv.mpf(1)/2 + s*h/X)
    for k,t in enumerate([v.real,v.imag,-v.real,-v.imag]):
        if t.a > gap+err:
            return k
    return None

def path(p,q,depth=0):
    k = label(p,q)
    if k is not None:
        return [k]
    if depth == 26:
        raise ArithmeticError(("uncertified",p,q))
    h = tuple((x+y)/2 for x,y in zip(p,q))
    return path(p,h,depth+1) + path(h,q,depth+1)

def degree(labels):
    # Labels 0,1,2,3 certify the open east,north,west,south half-planes.
    # Consecutive labels share an actual function value, hence cannot be
    # opposite. Lifting their central angles computes the exact winding.
    steps = [(b-a+1)%4-1 for a,b in zip(labels,labels[1:]+labels[:1])]
    assert all(-1 <= h <= 1 for h in steps) and sum(steps)%4 == 0
    return sum(steps)//4

corners = [(-.5,12.),(1.5,12.),(1.5,27.),(-.5,27.)]
cuts = [.5,11/16,51/64,1.]
edges = [[path((*corners[i],a),(*corners[(i+1)%4],a)) for i in range(4)]
         for a in cuts]
print("certified endpoint/slice counts",[(a,degree(sum(row,[])),sum(map(len,row)))
                                         for a,row in zip(cuts,edges)])
for j,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
    tracks = [path((*c,lo),(*c,hi)) for c in corners]
    faces = [degree(edges[j][i] + tracks[(i+1)%4] + edges[j+1][i][::-1] +
                    tracks[i][::-1]) for i in range(4)]
    assert sum(faces) == degree(sum(edges[j],[]))-degree(sum(edges[j+1],[]))
    print("a slab",lo,hi,"signed degrees [bottom,right,top,left]",faces,
          "corner-track panels",list(map(len,tracks)))
```
