```python
from fractions import Fraction
from math import isqrt
from collections import Counter
import sympy as s

# Simplify the exact closure certificate for the one-core reduction.
# Test whether it needs the fine count of vertices outside both the BFS
# path and the maximum-degree star, or even a BFS tree at all.
#
# For a falling tree path (just a geodesic from a maximum-degree vertex
# to a most distant vertex), there is one chosen vertex per level.
# For a 2r-vertex path in a maximum-degree-rooted BFS tree there are at
# most two per level. In both cases choose only levels >=4. For such v
# its closed-neighborhood maximum degree U_v is at most the population
# of five consecutive levels outside the maximum-degree star, minus 1.
# Its own degree costs only THREE levels.
A,B = 11,2
N = 511
ks = (2,1,0)

g = {}
for d in range(3,N+1):
    for k in ks:
        # Exact square of the minimum row charge f_k(a,d); no rounding.
        v = min(Fraction((2*a*d+k*(a+d))**2, a*d*(a+d)**2)
                for a in range(1,d+1))
        g[d,k] = v.numerator,v.denominator

def row_excludes(n,d,r,k):
    p,q=g[d,k]
    return (n*B)**2*p >= (2*r*B+k*A)**2*q

def window_excludes(n,d,r,two,three):
    w=max(0,2*r-7 if two else r-3)
    if not w: return B*n >= A*d
    q=n-d-1
    mult=2 if two else 1
    v=min(w*d,5*mult*q-w)
    u=min(w*d,3*mult*q-w) if three else v
    # M >= (n-w)/d + w^2/sqrt(uv).
    # All selected rows jointly give this by Cauchy and AM-GM.
    z=A*d-B*(n-w)
    return z<=0 or (w*w*B*d)**2 >= z*z*u*v

def leaf_excludes(n,d,r):
    H=10**6
    L=isqrt(H*H//d)
    J=isqrt(H*H//2)+1
    y=n-2*r
    return (y+2)*((H-L)**2-(J-L)**2)+(n*d//2)*(J-L)**2 <= y*H*H

# Even the coarsest two-per-level bound gives w^2<10M(n-d).
# This justifies N=511 without using the earlier, finer charge.
assert 40*6**3 <= 18**2*27 and (512-42)**2 > 18**2*512
methods=[(False,False),(False,True),(True,False),(True,True)]
cnt=Counter()
last={m:[] for m in methods}
for n in range(3,N+1):
    for d in range(3,n):
        low=max(isqrt(n-1)+1,n*n*B//(2*d*A)+1)
        for r in range(low,(n-d+2)//2+1):
            if any(row_excludes(n,d,r,k) for k in ks): continue
            cnt["after global"]+=1
            for method in methods:
                if window_excludes(n,d,r,*method): continue
                cnt[method]+=1
                if not leaf_excludes(n,d,r):
                    last[method].append((n,d,r))
print("Triples after the three global row tests, before windows:",cnt["after global"])
for m in methods:
    ts=last[m]
    print("(two-level multiplicity, own three-level charge)", m,
          "before leaf test:",cnt[m],"after:",len(ts),
          "residual:",ts if len(ts)<=15 else (ts[:3],ts[-3:]))

# Independently close the only exception to using K>0: deleting a core
# edge could produce an even path. Then G has <=2 leaves and <=2
# degree-three vertices, all other degrees being 2. If Delta=3 then
# 2r<=n-1. Bound S directly by its at most two leaf and six nonzero
# nonleaf terms. If Delta<=2, G is a cycle.
t=s.sqrt
Smax=2*(1-1/t(3))**2+6*(1/t(2)-1/t(3))**2
assert s.sign(1-Smax)==1
print("Path-plus-edge exception, exact upper bound for S:",s.simplify(Smax))

# The acyclic reduced case is a spider, not necessarily with distinct
# short-arm roots. With one arm of length 2, the expression below
# increases with the hub degree d>=3, since sqrt(d)-c/sqrt(d) does.
gap3=(2+1/t(2))/t(3)+1/t(2)-2
assert s.sign(gap3)==1
print("Nonstar reduced spider, least gap (d=3):",s.simplify(gap3))
```
