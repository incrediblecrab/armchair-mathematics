```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="comet61_"))
src = r'''
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
from collections import Counter

B = 1 << 104
Q = 1 << 16
A = 1 << 384
UN = dict(zip(range(61,67), (4393828086499,1464609362168,488203120724,
                              162734373576,54244791193,18071626959)))
LIMIT = 64

@lru_cache(None)
def broom(k,d,P):
    # rho of k leaves at the initial vertex of a d-edge handle, clamped
    # below at 2. Above 2 the scalar hub Schur function is increasing.
    if 2*(d+2) >= k*(d+1):
        return 2*P,2*P
    def sign(s):
        a,b = 0,1
        for _ in range(d):
            a,b = b,s*b-P*P*a
        return (s*s-k*P*P)*b-s*P*P*a
    l,h = 2*P,9*P
    while h-l>1:
        m=(l+h)//2
        z=sign(m)
        if z>0: h=m
        elif z<0: l=m
        else: return m,m
    return l,h

@lru_cache(None)
def transfer(d,s):
    # floor(A/S_d(s/Q)^2), computed without rounding the recurrence.
    a,b=0,1
    for _ in range(d):
        a,b=b,s*b-Q*Q*a
    return (A << (32*d))//(b*b)

def coarse(n):
    u=UN[n]
    # limb represented as (K,d), h=K+d+1. If all K off-path children
    # are reparented to a Perron maximum, the Rayleigh quotient cannot
    # decrease. Thus broom(K,d) is an upper radius for the whole bucket.
    for h in range(5,n//2+1):
        j=n-h
        for k in range(3,h):
            d=h-k-1
            r=broom(k,d,Q)[1]
            if r<=2*Q: continue
            for v in range(3,j):
                if h==j and v<k: continue
                e=j-v-1
                s=broom(v,e,Q)[1]
                if s<=2*Q: continue
                # Conditional on delta<U, use both upper radii on each side.
                x=min(r,s+1)
                y=min(s,r+1)
                a=transfer(d,x)//h
                b=transfer(e,y)//j
                if a*b*B*B <= LIMIT*(A*u)**2:
                    yield ((k,d),(v,e))
'''
(work/"screen.py").write_text(src)
exec(src)
print("workspace:",work,flush=True)
for n in range(61,67):
    keep=list(coarse(n))
    # deg(p) >= r > 2, so t <= K + 1_{d>0} - 3.
    fine=sum((k+(d>0)-2)*(v+(e>0)-2) for (k,d),(v,e) in keep)
    print(n,"coarse pairs at certified ratio <=64:",len(keep),
          "fine pairs before symmetry:",fine,flush=True)
```
