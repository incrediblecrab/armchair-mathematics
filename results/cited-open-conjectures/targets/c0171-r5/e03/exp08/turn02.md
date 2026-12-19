```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import isqrt
import sympy as sp

# Use the alternating ring, which has the same kW as every orientation.
# Let s be a terminal of maximum eccentricity T, and retain an s-v
# geodesic of length T and the other terminal b in every block.
# Deleting vertices of degree <=4 cannot increase R (paper, section 6.2).
# Thus this reduction applies whenever every NONTERMINAL off these paths
# has degree <=4; the original terminal degrees need not be bounded.
#
# Write h=T-q. If b is on the path it is p_q. Otherwise its only
# possible path neighbors are p_{q-1},p_q,p_{q+1}. We also allow b
# to become isolated. Test 4W_trim >= q+T, sufficient for every k>=4
# since a junction has eccentricity <= (k/2-1)q+T.
def profile(q,h,on,offsets):
    T = q+h
    b = q if on else T+1
    edges = [(i,i+1) for i in range(T)]
    if not on:
        edges += [(b,q+i) for i in offsets]
    d = Counter(x for e in edges for x in e)
    d[0] *= 2
    d[b] *= 2
    return tuple(sorted(Counter(d[x]*d[y] for x,y in edges).items()))

@lru_cache(None)
def weight(C):
    return sum((sp.Integer(c)/sp.sqrt(p) for p,c in C),sp.S.Zero)

S = 10**15
@lru_cache(None)
def enclosure(C):
    lo = hi = 0
    for p,c in C:
        v = isqrt(S*S//p)
        lo += c*v
        hi += c*(v + (v*v*p != S*S))
    return lo,hi

# Each score is (a*W-b)/den. Compare using certified integer intervals.
def cmp(X,Y):
    C,a,b,den = X
    F,e,f,g = Y
    l,u = enclosure(C)
    L,U = enclosure(F)
    if (a*l-b*S)*g > (e*U-f*S)*den: return 1
    if (a*u-b*S)*g < (e*L-f*S)*den: return -1
    return int(sp.sign(sp.simplify((a*weight(C)-b)*g-(e*weight(F)-f)*den)))

best = {}
counts = Counter()
zero = ((),0,0,1)
for q in range(1,5):
    for h in range(5):
        allowed = [i for i in (-1,0,1) if 0 <= q+i <= q+h]
        cases = [(True,())]+[(False,t) for n in range(len(allowed)+1)
                              for t in combinations(allowed,n)]
        for on,t in cases:
            C = profile(q,h,on,t)
            key = (q,h,"on" if on else "outside",t,C)
            margin = (C,4,2*q+h,1)
            counts["templates"] += 1
            counts["negative 4W-q-T"] += (cmp(margin,zero)<0)
            for name,score in [("4W-q-T, h=0" if h==0 else "4W-q-T, h>0",margin),
                               *(([("(W-q/2)/h",(C,2,q,2*h))]) if h else [])]:
                if name not in best or cmp(score,best[name][0])<0:
                    best[name] = (score,key)
            # q>=4 or h>=4 can be extended by inserting a degree-two
            # vertex on a 2--2 path edge, adding precisely 1/2 to W.
            for dq,dh in [(1,0)]*(q==4)+[(0,1)]*(h==4):
                F = profile(q+dq,h+dh,on,t)
                want = Counter(dict(C))
                want[4] += 1
                assert dict(F)==dict(want)
                counts["extension checks"] += 1

print(dict(counts))
for name,((C,a,b,den),key) in best.items():
    print(name, "minimum =",sp.simplify((a*weight(C)-b)/den),
          "at (q,h,b,offsets,products) =", key)
print("On extending q, 4W-q-T is unchanged. On extending h, it increases by 1.")
```
