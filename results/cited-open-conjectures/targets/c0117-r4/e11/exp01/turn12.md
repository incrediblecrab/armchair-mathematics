```python
from math import comb
from collections import Counter
import sympy as sp

# Width 3: separate endpoints (a,b,c) in column coordinates into c=1
# and c>=2. For c=1, removing the unique last-column box gives a
# two-row ballot path of length s-1. It admits reinsertion at time r
# exactly when its first down-step occurs by time r-1.
def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0

def cat(n):
    return comb(2*n, n)//(n+1)

def exact(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q

# Symbolic endpoint monotonicity: move one box from a to b.
a, b = sp.symbols("a b", integer=True, positive=True)
s = a+b+1
G = (s+1)*(a+2)*(b+1)/(2*(a+3)*(b+2))-1
J = (a+2)*(b+1)/((a+1)*b)-1
def move(z):
    return z.subs({a:a-1, b:b+1}, simultaneous=True)
print("On c=1, change in g/f:", sp.factor(move(G)-G))
print("On c=1, decrease in q-covector/f:", sp.factor(J-move(J)))

# On c>=2, log(x/(x+1)) is concave, so the hook product for g/f
# is minimized at (s-4,2,2). On c=1 it is maximized at balanced a,b.
# The q-covector is zero on c>=2 and nonnegative on c=1.
N = 160
counts = Counter()
least_positive = None
sample = []
for s in range(3, N+1):
    n = s-1
    L = cat(s)-1
    A = (s+1)*cat(s)-cat(s+1)
    V = (s+1)**2*cat(s)-2*(s+1)*cat(s+1)+cat(s+2)-1
    q, Y = A-L, V-2*A+L
    boundary = []
    for b0 in range(1, n//2+1):
        a0 = n-b0
        f0 = choose(n,b0)-choose(n,b0-1)
        f = exact(s*f0*(a0+1)*b0, (a0+2)*(b0+1))
        g = exact((s+1)*f*(a0+2)*(b0+1), 2*(a0+3)*(b0+2))-f
        j = s*f0-f
        z = f*((s+1)*L-Y)+g*(L+2*q)-j*(L+q)
        boundary.append((b0,f0,f,z))
    for x,y in zip(boundary,boundary[1:]):
        assert y[3]*x[2] >= x[3]*y[2]
    hs = sum(f0*f for _,f0,f,z in boundary)
    zs = sum(f0*z for _,f0,f,z in boundary)
    assert zs > 0
    if least_positive is None or zs*least_positive[2] < least_positive[1]*hs*L:
        least_positive = (s,zs,hs*L)
    if s>=6:
        # Minimum interior score/f vs maximum boundary score/f.
        den = 2*(s-1)
        gnum = (s+1)*(s-2)-den
        znum = den*((s+1)*L-Y)+gnum*(L+2*q)
        _,_,fmax,zmax = boundary[-1]
        assert znum*fmax > den*zmax
        counts["strict interior separations"] += 1
    for r in range(3,s+1):
        t = r-1
        h = z = 0
        prev = None
        for b0,f0,f,score in boundary:
            # Reflection at -1 counts paths with an initial t up-steps.
            not_yet = choose(n-t,b0)-choose(n-t,b0-t-1)
            e = f0-not_yet
            assert 0 <= e <= f0
            if prev:
                ep,fp = prev
                assert e*fp >= ep*f0
            prev = e,f0
            h += e*f
            z += e*score
        # The ballot tilt e/f0 increases with b, as does score/f.
        # This is the cross-multiplied Chebyshev covariance comparison.
        gap = z*hs-zs*h
        assert h>0 and gap>=0
        counts["strict ballot comparisons" if gap else "ballot ties"] += 1
    if s<=9:
        sample.append((s,hs,zs))
print("Width 3, 3<=s<=160:",dict(counts))
print("Latest first-hit group (s,H_s(marked),z_s):",sample)
from fractions import Fraction
print("Smallest normalized latest score z_s/(H_s(marked)*L):",
      least_positive[0],Fraction(least_positive[1],least_positive[2]))
```
