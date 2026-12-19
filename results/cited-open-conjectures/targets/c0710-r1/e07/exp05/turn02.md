```python
from itertools import chain, combinations
from fractions import Fraction
from math import gcd, isqrt

exceptions = [(8,26,28,30), (14,38,40,52), (19,33,37,39)]

def inspect(D, show_r2=False):
    a,b,c,s = D
    radii, r2 = {}, set()
    for i,j,k,l in ((a,b,c,s), (a,c,b,s), (a,s,b,c)):
        x,y = (i+j)**2, (i-j)**2
        for sign in (-1,1):
            # Swapping the two columns in both rows exchanges A and B
            # without changing U. Fix the first row and vary the second.
            z,w = (k+sign*l)**2, (k-sign*l)**2
            t,r = w-y, x-z
            assert t or r
            if t*r <= 0:
                continue
            t,r = abs(t),abs(r)  # A:B = t:r
            num,den = (x*t+y*r)*(t+r), 4*t*r
            if show_r2:
                r2.add(Fraction(num,den))
            if num <= s*s*den:
                continue
            # sqrt(num/den) = sqrt(num*den)/den
            v = isqrt(num*den)
            if v*v == num*den:
                U = Fraction(v,den)
                radii[U] = radii.get(U,0) + 8
    if show_r2:
        print("57:", D, "all positive-system U^2:", [str(v) for v in sorted(r2)])
    for U,multiplicity in sorted(radii.items()):
        h = (U-s)/2
        H,K = h.numerator,h.denominator
        anchors = sorted((s+e*d)//2 for d in D for e in (-1,1))
        hits = [(n,isqrt(H*(H+n*K))) for n in anchors
                if isqrt(H*(H+n*K))**2 == H*(H+n*K)]
        print("D, U, signed multiplicity, H/K, anchor (index,root) hits:",
              D, str(U), multiplicity, str(h), hits)
    return len(radii)

assert sum(inspect(D,True) for D in exceptions) == 0
assert sum(inspect(D) for D in chain(combinations(range(1,77,2),4),
                                    combinations(range(2,77,2),4))) == 5
```
