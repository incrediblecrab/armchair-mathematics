```python
from fractions import Fraction as F
from itertools import combinations
from math import factorial, isqrt
from collections import Counter
import numpy as np
import time

# Bound the height sums on ALL chords, not just on the shortest chord.
# A chord attaining the greatest sum-slope in its class needs a different
# chord attaining that slope. If only one partner can reach a required
# lower bound, propagate that bound back onto the partner.
D, H = 10**8, 10**6
def length_bounds(p):
    lo, hi = [0], [0]
    for k in range(1, p//2+1):
        a, b = F(3141592653589793*k, 10**15*p), F(3141592653589794*k, 10**15*p)
        def T(x, n):
            return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(n+1))
        l, u = 2*D*T(a, 5), 2*D*T(b, 6)
        lo.append(l.numerator//l.denominator)
        hi.append(-(-u.numerator//u.denominator))
    return np.array(lo, np.int64), np.array(hi, np.int64)

def screen(p):
    A = sorted({x*x % p for x in range(p)})
    n = len(A)
    C = [[] for _ in range(p)]
    for i, j in combinations(range(n), 2):
        t = A[j]-A[i]
        C[(A[i]+A[j]) % p].append((i,j,min(t,p-t)))
    I,J,K = np.array([c for c in C if c], dtype=np.int64).transpose(2,0,1)
    l,u = length_bounds(p)
    l,u = l[K],u[K]
    # The largest possible product in the integer calculations below.
    assert (2*H*D//int(l.min())+2)*int(u.max())+D < 2**63
    row = np.arange(len(I))
    col = np.arange(I.shape[1])
    ceil = lambda a,b: (a+b-1)//b
    def propagate(low,high,sl,su,limit):
        for step in range(1,limit+1):
            sl = np.maximum(sl,low[I]+low[J])
            su = np.minimum(su,high[I]+high[J])
            if (sl>su).any():
                return None,step
            tl,tu = sl*D//u, ceil(su*D,l)
            # For each chord, compute the largest possible sum-slope on
            # any OTHER chord. Track the maximizing chord to propagate
            # a lower bound when all alternatives are strictly smaller.
            win = tu.argmax(axis=1)
            best = tu[row,win].copy()
            tu[row,win] = -1
            second = tu.max(axis=1)
            target = np.where(col == win[:,None], second[:,None], best[:,None])
            if (tl>target).any():
                return None,step
            nu = np.minimum(su, ceil(target*u,D))
            nl = sl.copy()
            tl[row,win] = -1
            req = tl.max(axis=1)
            forced = req > second
            rr,cc = row[forced],win[forced]
            nl[rr,cc] = np.maximum(nl[rr,cc],req[forced]*l[rr,cc]//D)
            if (nl>nu).any():
                return None,step
            a,b = low.copy(),high.copy()
            np.maximum.at(a,I,nl-high[J])
            np.maximum.at(a,J,nl-high[I])
            np.minimum.at(b,I,nu-low[J])
            np.minimum.at(b,J,nu-low[I])
            if (a>b).any() or b.max()<H:
                return None,step
            if (np.array_equal(a,low) and np.array_equal(b,high)
                    and np.array_equal(nl,sl) and np.array_equal(nu,su)):
                return (a,b,nl,nu),step
            low,high,sl,su = a,b,nl,nu
        return (low,high,sl,su),limit
    res,steps = propagate(np.zeros(n,np.int64),np.full(n,H,np.int64),
                          np.zeros_like(I),np.full_like(I,2*H),50)
    if res is None:
        return ("excluded without branching",steps)
    a,b,sl,su = res
    anchors = np.flatnonzero(b==H)
    left, hist = [], Counter()
    for i in anchors:
        aa = a.copy()
        aa[i] = H
        branch,s = propagate(aa,b,sl,su,60)
        if branch is not None:
            left.append(A[i])
        else:
            hist[s] += 1
    return (len(anchors),"maximum branches; exclusions by round",dict(hist),"unresolved",left)

start = time.monotonic()
for p in range(47,1600,16):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):
        continue
    print(p, screen(p),flush=True)
    if time.monotonic()-start > 215:
        break
```
