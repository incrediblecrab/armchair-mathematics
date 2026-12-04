```python
from math import isqrt, ceil
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog

S = 10**8
def up(q):
    z = isqrt(q)
    return z + (z*z != q)

@lru_cache(None)
def w(d,e):
    return Q((S*(d+e)-isqrt(4*S*S*d*e)+d*e-1)//(d*e),S)

# At saturated slack h=D-2, plant the D-star. Every partial tree
# extends to a spanning tree whose diameter path omits at most h vertices.
# In particular the BFS tree of B(v,2), of diameter <=4, gives
# |B(v,2)|<=h+5. Thus at most TWO outside vertices touch N[v].
# As in turn 2, outside components are paths attached only at ends.
# For F, truncate a one-ended component to <=2 vertices: subdividing
# its final (nonleaf,leaf) edge can only decrease F. A two-ended
# component uses BOTH attachment sites unless it is a singleton, and
# needs at most 3 vertices. So a dominating representative has n'<=D+5.
# F <= n'-2 sqrt(n'-1) <= D+5-2 sqrt(D+4) <= D-2 for D>=9.
assert 4*(9+4) >= 7**2

# Fixed-rank search may choose a smallest counterexample of that rank.
# Deleting its t leaves preserves positive cycle rank and loses <=1
# in radius. Adding the leaves back costs >=t/(sqrt(D)+sqrt(D0))
# in R: at a support with initial degree a and final degree b the
# telescoped gain is >=sqrt(b)-sqrt(a). D0<=min(D,h+4-t).
def leaves_safe(D,t,h):
    D0 = min(D,h+4-t)
    if D0<2: return True
    z = t*t-D-D0
    return z>=0 and z*z>=4*D*D0

@lru_cache(None)
def coeff(D):
    return (Q(2*S,2*S+up(2*D*S*S)),
            Q(2*isqrt(D*S*S)-up(2*D*S*S),D*S))

# Dual of a path-profile relaxation. A budget (K,L,T,E) charges once
# per outsider, per non-backbone edge, per original leaf and per endpoint.
# For an outsider, K and any leaf charge are split across its incidences.
# Work with upper-rounded edge costs, but verify the dual exactly.
@lru_cache(None)
def rows(D):
    rr = []
    def add(a,b,c,d,rhs):
        rr.append(((Q(a),Q(b),Q(c),Q(d)),rhs))
    for d in range(1,D+1):
        for e in range(1,d+1):
            add(Q(1,d)+Q(1,e),1,int(d==1)+int(e==1),0,w(d,e))
        for e in range(3,D+1):
            add(Q(1,d),1,int(d==1),0,w(d,e)+2*w(e,2)/(e-2))
        for e in range(2,D+1):
            add(Q(1,d),1,int(d==1),Q(1,e-1),w(d,e)+w(e,2)/(e-1))
    add(0,0,1,1,w(1,D))
    return rr

@lru_cache(None)
def numeric(D):
    rr = rows(D)
    return (-np.array([[float(a) for a in v] for v,b in rr]),
            -np.array([float(b) for v,b in rr]))

certs = defaultdict(list)
def path_safe(D,t,h,c):
    obj = (h+1,c+h+1,t,2)
    if any(sum(a*b for a,b in zip(z,obj))<=h*S for z in certs[D]):
        return True
    A,b = numeric(D)
    sol = linprog(obj,A_ub=A,b_ub=b,bounds=(0,None),method="highs")
    assert sol.success
    if sol.fun>h+1e-6: return False  # never an exclusion
    z = tuple(max(0,ceil(x*S)+30) for x in sol.x)
    if not all(sum(x*y for x,y in zip(z,a))>=b*S for a,b in rows(D)):
        return False
    certs[D].append(z)
    return sum(a*b for a,b in zip(z,obj))<=h*S

def survives(c,D,t,h):
    if h<D-2 or h<t-2 or D<=8 or h==D-2: return False
    a,b = coeff(D)
    if (1-a-b)*t+(c-1)*(1-2*a)<=h: return False
    if c>(h+1)*(D-1): return False
    u=h+2-t
    if c>(u+1)*(min(D,u+2)-1): return False
    if leaves_safe(D,t,h): return False
    return not path_safe(D,t,h,c)

# Search for the FIRST unexcluded rank. Necessary D bound:
# D-2 <= h < t+c-1 < 2sqrt(D)+c-1, so (sqrt(D)-1)^2<c+2.
for c in range(9,81):
    found = []
    for D in range(9,(1+up(c+2))**2+1):
        a,b = coeff(D)
        for t in range(2*up(D)+1):
            U = (1-a-b)*t+(c-1)*(1-2*a)
            for h in range(max(t-2,D-1),ceil(U)):
                if survives(c,D,t,h):
                    found.append((D,t,h))
                    break
            if found: break
        if found: break
    if found:
        print("first rank not excluded; (D,t,h):",c,found)
        break
    print("rank excluded",c)

# Separately test whole slack levels without assuming minimality under
# leaf deletion (a smaller graph could have a DIFFERENT slack).
# Including c=0 is harmless; for r=1 directly R>=1.
for h in range(7,15):
    first = None
    for D in range(9,h+2): # saturated D=h+2 already excluded
        cmax = (h+1)*(D-1)
        for t in range(h+3):
            u=h+2-t
            c=min(cmax,(u+1)*(min(D,u+2)-1))
            a,b=coeff(D)
            if (1-a-b)*t+(c-1)*(1-2*a)<=h: continue
            if not path_safe(D,t,h,c):
                first=(D,t,c)
                break
        if first: break
    print("slack",h,"first unexcluded (D,t,rank upper bound)",first)
    if first: break
print("exact LP certificates retained:",{d:len(v) for d,v in certs.items() if v})
```
