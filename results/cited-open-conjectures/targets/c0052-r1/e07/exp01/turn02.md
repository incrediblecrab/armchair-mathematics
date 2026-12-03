```python
import sys, time
from pathlib import Path

work = Path("/tmp/schett_switch_shmebnbe")
sys.path.insert(0, str(work))
import switch_search as S

driver = r'''
import time
from fractions import Fraction
from math import gcd
import switch_search as S

def dyadic_sign(q, num, den):
    v = q[0]
    if den == 1:
        k = (num & -num).bit_length()-1
        h = num >> k
        if h == 1:
            for a in q[1:]:
                v = (v << k) + a
        else:
            for a in q[1:]:
                v = ((v*h) << k) + a
    else:
        k = den.bit_length()-1
        shift = 0
        for a in q[1:]:
            shift += k
            v = v*num + (a << shift)
    return (v>0)-(v<0)

original_mesh = S.mesh
def mesh(q):
    m = len(q)-1
    if not q[0] or not q[-1]:
        return None
    lo, hi = -S.bound2(q[::-1]), S.bound2(q)
    signs = {Fraction(0): (q[-1]>0)-(q[-1]<0)}
    def add(h, e):
        num, den = h<<max(e,0), 1<<max(-e,0)
        g = gcd(num,den)
        num, den = num//g, den//g
        signs[Fraction(num,den)] = dyadic_sign(q,num,den)
    def certificate():
        points = []
        prev = 0
        for x,s in sorted(signs.items()):
            if s and s!=prev:
                points.append((x.numerator,x.denominator))
                prev=s
        return points if len(points)==m+1 else None
    for e in range(lo,hi+1):
        add(1,e)
    pts = certificate()
    if pts:
        return pts
    # Refine the crowded part first; signs, not spacing assumptions,
    # are the certificate. Fall back to the full mesh if necessary.
    for bits in range(1,7):
        D = 1<<bits
        for e in range(lo,min(hi,32)):
            for h in range(D+1,2*D,2):
                add(h,e-bits)
        pts = certificate()
        if pts:
            return pts
    return original_mesh(q)

S.mesh = mesh
def batch(L,b=None):
    if b is None:
        comps=None
    else:
        comps=[(2,)*L+(5,)*a+(3,)*b+(5,)*(L-a) for a in range(L+1)]
        comps.append((3,)*b+(5,)*L+(2,)*L)
    start=time.monotonic()
    S.run(L,compositions=comps)
    print("TIMING",L,b,round(time.monotonic()-start,2),"seconds",flush=True)
'''
(work/"switch_driver.py").write_text(driver)
import switch_driver as D
D.batch(16)
D.batch(32,1)
```
