```python
from functools import lru_cache
from math import isqrt
import sympy as sp

# A diameter certificate for arbitrary block orders. Let P be a geodesic
# from terminal s to v of length T=max(ecc(a),ecc(b)); b is the other
# terminal. Write h=T-q. In an alternating ring delete off-P vertices
# other than b, peeling block degrees <=4. Each individual deletion is
# R-nonincreasing (paper sec. 6.2), so W_trim <= W. Terminals remain
# doubled, even if their two block degrees have become different.
#
# Make H from just TWO trimmed copies, identified at s only.
# The two copies of v are distance 2T. Relative to 2W_trim, only the
# now-single outer b degrees change. For d=trimmed block degree of b:
# R(H) = 2W_trim + E,
# E=(2-sqrt(2))/sqrt(d) * sum_{x~b} 1/sqrt(d_H(x)).
# Isolated vertices cost nothing. Yang-Lu on the component of s gives
# 2W >= T+sqrt(2)-1-E. Thus E <= h/2+sqrt(2)-1 suffices for
# 4W >= q+T and hence for all even ring sizes and all orientations.
#
# Off P, every neighbor of b has degree >=5 after peeling. On P, if
# b lies on P, its only P-neighbors are its predecessor and successor;
# only v can have degree 1, and only when h=1. If b lies outside P,
# it has <=3 P-neighbors, all of degree >=2 (including v if adjacent
# to b, and counting the doubled degree at s).
#
# For h=0 no degree bound is needed: chain N alternating untrimmed
# blocks. R=N*W+O_B(1) from the two end corrections, diameter >= N*q;
# divide Yang-Lu by N and take N to infinity.
S = 10**20

@lru_cache(None)
def root_bounds(p):
    a = isqrt(S*S // p)
    return a, a + int(a*a*p != S*S)

def safe(d,h,on):
    if not d:
        return True
    lone = int(on and h==1)
    n1 = min(d,lone)
    n2 = min(d-n1, (2 if on else 3)-n1)
    n5 = d-n1-n2
    # E=(2-sqrt(2))*(n1/sqrt(d)+n2/sqrt(2d)+n5/sqrt(5d)).
    L=U=0
    for p,c in ((d,n1),(2*d,n2),(5*d,n5)):
        l,u=root_bounds(p)
        L+=c*l
        U+=c*u
    l,u=root_bounds(2)  # sqrt(2)=2/sqrt(2)
    if 2*(2*S-2*l)*U <= S*(h*S+4*l-2*S):
        return True
    if 2*(2*S-2*u)*L > S*(h*S+4*u-2*S):
        return False
    E=(2-sp.sqrt(2))*(n1/sp.sqrt(d)+n2/sp.sqrt(2*d)+n5/sp.sqrt(5*d))
    return bool(sp.simplify(sp.Rational(h,2)+sp.sqrt(2)-1-E)>=0)

print("h, largest initial interval 0..d certified (on P, outside P, combined)")
for h in range(1,11):
    ends=[]
    for on in (True,False):
        d=0
        while safe(d+1,h,on):
            d+=1
        ends.append(d)
    print(h,*ends,min(ends))
print("h>=1 always uses the h=1 bound or better. The original common")
print("terminal degree bounds d from above; other degrees and block order are unrestricted.")
```
