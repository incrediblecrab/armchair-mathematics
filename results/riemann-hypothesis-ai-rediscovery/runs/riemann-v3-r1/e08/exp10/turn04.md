```python
from math import factorial
from functools import lru_cache
from fractions import Fraction as F
from mpmath import iv

iv.dps = 28
N, M = 16, 8
B = [(1,6),(-1,30),(1,42),(-1,30),(5,66),(-691,2730),(7,6),(-3617,510)]
C = [iv.mpf(b)/(d*factorial(2*j)) for j,(b,d) in enumerate(B,1)]
# On the new box, |s+k| < 38 for 0 <= k < 16. The EM remainder
# is bounded by 4*(38/6)^16 * X^(1-Re(s)-16)/(Re(s)+15).
assert 4*34**2 + 33**2 < 4*38**2
assert 4*38**16 * 2**17 < 6**16 * 16**14 * 4 * 14
err = iv.mpf(1)/2**17

@lru_cache(maxsize=4096)
def xs(lo,hi):
    a = iv.mpf([lo,hi])
    return N+a, [iv.log(k+a) for k in range(N+1)]

def label(p,q,gap):
    (xl,xh),(yl,yh),(al,ah) = [sorted(v) for v in zip(p,q)]
    s = iv.mpc([xl,xh],[yl,yh])
    X,L = xs(al,ah)
    h = iv.mpc(C[-1])
    for j in range(M-1,0,-1):
        h = C[j-1] + h*(s+2*j-1)*(s+2*j)/(X*X)
    v = sum(iv.exp(-s*l) for l in L[:-1])
    v += iv.exp(-s*L[-1])*(X/(s-1)+iv.mpf(1)/2+s*h/X)
    for k,t in enumerate((v.real,v.imag,-v.real,-v.imag)):
        if t.a > gap+err:
            return k

def path(p,q,gap,depth=0):
    k = label(p,q,gap)
    if k is not None:
        return [k]
    if depth >= 28:
        raise ArithmeticError((p,q))
    mid = tuple((x+y)/2 for x,y in zip(p,q))
    return path(p,mid,gap,depth+1) + path(mid,q,gap,depth+1)

def degree(row):
    d = [(b-a+1)%4-1 for a,b in zip(row,row[1:]+row[:1])]
    assert all(abs(t)<=1 for t in d) and sum(d)%4 == 0
    return sum(d)//4

def rect(x0,x1,y0,y1):
    return [(x0,y0),(x1,y0),(x1,y1),(x0,y1)]

def edges(box,a,gap):
    return [path((*p,a),(*q,a),gap) for p,q in zip(box,box[1:]+box[:1])]

box = rect(-.5,1.5,29.,34.)
cuts = [.5,9/16,5/8,11/16,3/4,55/64,1.]
gap = iv.mpf(1)/256
rows = [edges(box,a,gap) for a in cuts]
ns = [degree(sum(row,[])) for row in rows]
print("slice a, count, panels:",[(a,n,len(sum(row,[]))) for a,n,row in zip(cuts,ns,rows)])
for j,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
    tracks = [path((*c,lo),(*c,hi),gap) for c in box]
    faces = [degree(rows[j][i]+tracks[(i+1)%4]+rows[j+1][i][::-1]+tracks[i][::-1])
             for i in range(4)]
    assert sum(faces) == ns[j]-ns[j+1]
    print("slab",lo,hi,"net [bottom,right,top,left]",faces)
assert ns[0] == ns[-1] == 2

# Certify the endpoint moment bounds by subdividing the argument-principle
# contour into two small reflection-invariant rectangles. Count one in each
# forces a simple fixed point of s -> 1-conj(s); there are no other zeros.
rad = F(1,512)
centers = [30+F(435,1024),32+F(958,1024)]
intervals = [(c-rad,c+rad) for c in centers]
for l,h in intervals:
    b = rect(float(F(1,2)-rad),float(F(1,2)+rad),float(l),float(h))
    row = sum(edges(b,1.,iv.mpf(1)/65536),[])
    print("zeta height interval",str(l),str(h),"count",degree(row),"panels",len(row))
    assert degree(row) == 1

(l,h),(L,H) = intervals
for key,lo,hi in [("p1",l+L,h+H),("p2",l*l+L*L,h*h+H*H),
                  ("2p2-p1^2",(L-h)**2,(H-l)**2)]:
    print(key,"in",str(lo),str(hi))
```
