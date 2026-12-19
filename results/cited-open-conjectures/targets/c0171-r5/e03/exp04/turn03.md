```python
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache

S = 10**8
def ceilroot(q):
    z = isqrt(q)
    return z + (z*z != q)

@lru_cache(None)
def w(a,b):
    # Upper bound, in units of 1/S, for (1/sqrt(a)-1/sqrt(b))^2.
    return (S*(a+b)-isqrt(4*S*S*a*b)+a*b-1)//(a*b)

@lru_cache(None)
def path_budget(D):
    # Plant an induced path of order 2r-1. There are h+1 outsiders.
    # An outsider of degree d pays K/d per incident edge.
    K = max(Q(w(d,e)*d*e,d+e)
            for d in range(1,D+1) for e in range(1,d+1))
    # Internal path site of degree e>=3 has e-2 outsider incidences.
    # Split the cost of its two backbone incidences among them.
    K = max(K, max(d*(w(d,e)+Q(2*w(e,2),e-2))
                   for d in range(1,D+1) for e in range(3,D+1)))
    # An endpoint of degree 1 pays for its entire backbone edge.
    # An endpoint of degree e>=2 pays its backbone share and any
    # outsider incidence costs not already covered by K/d.
    E = max(Q(w(1,D)),
            max(w(e,2)+(e-1)*max(Q(0),max(w(d,e)-K/d
                for d in range(1,D+1))) for e in range(2,D+1)))
    return K/S,E/S

for D in range(3,13):
    K,E = path_budget(D)
    h0 = max(0,D-2)
    hmin = max(h0, (K+2*E)//(1-K)+1) if K<1 else None
    print("Delta",D,"K",K,"endpoint",E,"F<h for all h >=",hmin)

def coeff(D):
    a = Q(2*S,2*S+ceilroot(2*D*S*S))
    b = Q(2*isqrt(D*S*S)-ceilroot(2*D*S*S),D*S)
    return a,b

def survivors(c):
    out = []
    # At t=D the first-screen margin is c+1 - (sqrt(2)*x-2+4c/(x+2)),
    # x=sqrt(2D); t=D is worst against max(t,D)-2.
    for D in range(3, (c+3)**2//4+1):
        a,b = coeff(D)
        t = 0
        while True:
            U = (1-a-b)*t+(c-1)*(1-2*a)
            if U <= t-2: break
            for h in range(max(t,D)-2, -(-U.numerator//U.denominator)):
                if D<=12:
                    K,E = path_budget(D)
                    if K*(h+1)+2*E<=h: continue
                # Rank is at most (h+1)(D-1): delete the induced path
                # edges and count all remaining edges at the outsiders.
                if c>(h+1)*(D-1): continue
                # Deleting ALL original leaves preserves c and leaves a
                # connected graph with radius >=r-1 and slack h'<=h+2-t.
                # Its degree is <=min(D,h'+2) by the spanning-star bound.
                u = h+2-t
                if u<0 or c>(u+1)*(min(D,u+2)-1): continue
                out.append((D,t,h))
            t += 1
    return out

for c in range(5,31):
    sol = survivors(c)
    print("rank",c,"surviving (Delta,t,h):",len(sol),sol[:5])
```
