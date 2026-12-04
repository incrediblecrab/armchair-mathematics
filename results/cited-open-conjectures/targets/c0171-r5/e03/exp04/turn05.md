```python
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

S = 10**8

@lru_cache(None)
def lo(a):
    return isqrt(S*S//a)  # floor(S/sqrt(a))

@lru_cache(None)
def hi(a):
    z = lo(a)
    return z + (a*z*z != S*S)

@lru_cache(None)
def w(d,e):
    return Q((S*(d+e)-isqrt(4*S*S*d*e)+d*e-1)//(d*e),S)

@lru_cache(None)
def path(D):
    K = max(w(d,e)*d*e/(d+e) for d in range(1,D+1) for e in range(1,d+1))
    K = max(K,max(d*(w(d,e)+2*w(e,2)/(e-2))
                  for d in range(1,D+1) for e in range(3,D+1)))
    E = max(w(1,D),max(w(e,2)+(e-1)*max(Q(0),max(w(d,e)-K/d
                for d in range(1,D+1))) for e in range(2,D+1)))
    return K,E

# Contract the closed neighborhood of a degree-D vertex v to o; simplify
# parallel edges. A center-rooted BFS tree of the contracted graph H
# lifts to a spanning tree of G by expanding o to the original star.
# Every tree path gains at most two edges, so r(G)<=r(H)+1 and
# h(H)<=q=h+2-D. Hence p=deg_H(o)<=q+2. If p=0, G has radius one.
#
# Compare the two edge sums. For each edge between two neighbors of v,
# give each end of degree a a credit 1/(2 sqrt(Da)); their sum is
# at most the edge weight. Give the same credit to the inside end of
# a crossing edge; its residual is >=1/sqrt(Db)-1/(2D), where b
# is the outside end's degree. Including its edge to v, every neighbor
# of v thus earns (a+1)/(2 sqrt(Da)), at least 1/sqrt(D)+k*bonus,
# where k<=min(p,a-1) counts its crossing edges.
#
# For an outside neighbor x of o, let e=deg_H(x) and k be the number
# of original edges crossing to x. Then b=e+k-1. Losing the H edge
# ox costs 1/sqrt(pe); losses on OTHER H edges are at most the sum,
# at their affected ends, of (1/sqrt(e)-1/sqrt(b)), since the other
# factor is <=1. This also covers edges with two affected ends.
@lru_cache(None)
def contraction(D,p,M):
    bonus = min(((a+1)*lo(D*a)//2-hi(D))//min(a-1,p)
                for a in range(2,D+1))
    assert bonus>=0
    worst, arg = -10**30,None
    for e in range(1,min(D,M)+1):
        for k in range(1,D-e+2):
            b=e+k-1
            loss = hi(p*e)+(e-1)*(hi(e)-lo(b))
            loss -= k*(bonus+lo(D*b)-(S+2*D-1)//(2*D))
            if loss>worst: worst,arg=loss,(e,k)
    return D*lo(D)-p*worst,arg

def via_star(D,h):
    q=h+2-D
    safe=True
    worst=(10**30,None)
    for p in range(1,q+3):
        for even in (False,True):
            if even and p>2: continue
            gain,arg=contraction(D,p,2 if even else q+2)
            # Even paths of order >=4 have gap sqrt(2)-3/2;
            # P2 has gap zero. Otherwise induct on smaller h or (c,n).
            target=(5*S//2-2*lo(2)) if even else S
            margin=gain-target
            if margin<worst[0]: worst=(margin,(p,even,arg))
            if margin<0: safe=False
    return safe,worst

def slack_test(h):
    left=[]
    for D in range(3,h+3):
        K,E=path(D)
        if K*(h+1)+2*E<=h: continue
        yes,worst=via_star(D,h)
        if not yes: left.append((D,worst))
    return left

for h in range(3,31):
    left=slack_test(h)
    print("h",h,"unexcluded degrees and worst relaxed profiles:",left[:4])
    if left: break

print("previous first rank survivor: D=12, t=6, c=54, h=11:",
      via_star(12,11),"margin units 1/",S)
print("D=9:",[(h,via_star(9,h)) for h in range(7,11)])
```
