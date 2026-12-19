```python
from functools import lru_cache
from itertools import combinations
from math import isqrt

# Long arms, all cap sizes and cycle ranks. Choose a geodesic P from
# the arm tip to a farthest cap vertex maximizing the sum of its degrees.
# If an outside vertex x meets three consecutive P vertices, it can
# replace the middle one on P, so that middle degree is at least d(x).
Q = 1 << 48
@lru_cache(maxsize=500000)
def W(p):
    return isqrt(Q*Q//p)

def U(p):
    z = W(p)
    return z + (z*z*p != Q*Q)

# Old degrees of P-neighbors, at an interior vertex, the penultimate
# vertex, and the far endpoint. The arm tip and its neighbor have no
# off-path neighbors. A crossing edge gets its share of path-edge loss.
NB = ((2,2), (2,1), (2,))
patterns = [set() for _ in range(4)]
for triple in ((0,0,0),(0,0,1),(0,1,2)):
    for t in range(4):
        patterns[t].update(combinations(triple,t))

def charge(d,j,q):
    nb = NB[j]
    h = len(nb)
    loss = sum(U(h*b)-W((h+q)*b) for b in nb)
    return W(d*(h+q)) - (loss+q-1)//q

def mincharge(d,j,H,swapped):
    h = len(NB[j])
    lo = max(1,d-h) if swapped else 1
    hi = H-h
    # In x=sqrt(h+q) the exact charge is c/x-A/(x*(x+sqrt(h)))
    # with c,A positive. The derivative has the sign of
    # -c+A*(2*x+sqrt(h))/(x+sqrt(h))**2, decreasing in x.
    # Thus the minimum on the entire q interval is at an endpoint.
    return min(charge(d,j,lo),charge(d,j,hi))

# Give each outside vertex credit u/Q. For each internal off-path
# edge of degrees d,s we allocate f[d]/Q and f[s]/Q to its endpoints.
# Unlike an equal split this handles disparate degrees. The whole
# assignment is certified by checking f[d]+f[s] <= floor(Q/sqrt(ds)).
def certificate(H, lower_delta, reroute):
    base = 2*W(2)-3*Q//2
    k = lower_delta-2  # at least this many vertices outside P
    u = (-base)//k+1
    f = [0]*(H+1)
    for d in range(1,H+1):
        a = [mincharge(d,j,H,False) for j in range(3)]
        b = [mincharge(d,j,H,True) for j in range(3)] if reroute else a
        for t in range(min(3,d)+1):
            credit = min(sum((b if t==3 and i==1 else a)[j]
                             for i,j in enumerate(p)) for p in patterns[t])
            if d==t:
                if credit<u:
                    return False, ("no internal edge",d,t,credit,u)
            else:
                f[d] = max(f[d], -((credit-u)//(d-t)))
    slack,lim = Q,None
    for d in range(1,H+1):
        for s in range(d,H+1):
            z = W(d*s)-f[d]-f[s]
            if z<0:
                return False, ("edge budget",d,s,z)
            if z<slack:
                slack,lim = z,(d,s)
    return True, ("gap numerator",base+k*u,"denominator",Q,
                  "least edge slack numerator",slack,"at degrees",lim)

for reroute in (False,True):
    lower = 82  # previous exact certificate covers Delta<=81
    last = lower-1
    for upper in (128,192,256,384,512,768,1024,1536,2048):
        if upper<lower:
            continue
        ok,details = certificate(upper,lower,reroute)
        if ok:
            print("reroute",reroute,"certified Delta",lower,"through",upper,details)
            last,lower = upper,upper+1
            continue
        lo,hi = lower-1,upper
        while hi-lo>1:
            mid = (lo+hi)//2
            if certificate(mid,lower,reroute)[0]:
                lo = mid
            else:
                hi = mid
        if lo>=lower:
            print("reroute",reroute,"certified Delta",lower,"through",lo,
                  certificate(lo,lower,reroute)[1])
            last = lo
        # The last singleton may allow a slightly smaller required credit.
        while last<upper and certificate(last+1,last+1,reroute)[0]:
            last += 1
        print("reroute",reroute,"contiguous bound",last,"next obstruction",
              certificate(last+1,last+1,reroute)[1])
        break
```
