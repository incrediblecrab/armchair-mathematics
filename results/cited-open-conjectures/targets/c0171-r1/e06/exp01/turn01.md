```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

S = 10**12
@lru_cache(None)
def lo(x):
    x = F(x)
    return F(isqrt((x.numerator*S*S)//x.denominator), S)
def hi(x):
    y = lo(x)
    return y if y*y == x else y + F(1,S)

# In the cyclic block, from any edge one can descend to a strictly
# smaller degree-product edge sharing an endpoint, until reaching a bridge.
# For an unarmed--unarmed edge the descent must cross an unarmed--armed
# edge first, so its product is strictly greater than 6*3.
@lru_cache(None)
def deletion(d,K):
    # Upper bounds on the gain at a surviving neighbor, in units of
    # 1/sqrt(deg(neighbor)). Split a simultaneous change symmetrically.
    best = [F(-1), F(-1)]
    for armed in (0,1):
        for b in range(2+armed,K+1):
            if not armed and b*d <= 18:
                continue
            q = b-1
            if armed:
                # One arm edge; all other block neighbors have degree >=3.
                m0, m1 = 3, 3
            else:
                # An armed neighbor is possible only when b>=6.
                m0 = min(18//b+1, 3) if b>=6 else 18//b+1
                m0 = max(2,m0)
                m1 = max(m0, min(3,18//d+1))
            if m0>K and q>armed:
                continue
            outside = hi(F(1,m0))
            inside = (hi(F(1,m1))+hi(F(1,m1-1)))/2
            j = min(d-1,q-armed)
            num = armed + (q-armed)*outside + j*max(F(0),inside-outside)
            bound = num/(q+lo(q*(q+1)))
            best[armed] = max(best[armed],bound)
    return max(best)

t = hi(F(1,2))
@lru_cache(None)
def blockbound(N,K):
    # Reverse edgewise AM-GM for block degrees between 2 and K.
    return max(lo(N-1), N*lo(2*K)/(K+2))

def profile(r,d,n,long):
    K = n-2*r+2   # A spanning tree containing a whole maximum-degree star.
    if d>K or deletion(d,K)<=lo(F(1,d)):
        return None
    for k in range(1,(n-long)//2+1):
        N = n-k-long
        if d>=N:
            continue
        # Distance levels in C at v: level 1 has size d; every
        # nonterminal positive level has >=2 vertices by biconnectivity.
        h = max(1,r-1-long)
        if N < 1+d+(2*h-3 if h>=2 else 0):
            continue
        rc = max(1,r-1-long)
        Kc = min(N-1,N-2*rc+2,K)
        if Kc<d:
            continue
        A = min(K,Kc+1)
        # Attaching arms to C: the core-edge loss per armed root is
        # <= 1/(2 sqrt(2) sqrt(final root degree)).
        gain = ((k-long)*(1-t/2)+long*(lo(F(1,2))-t/2))/hi(A) + long*lo(F(1,2))
        B = max(F(rc),blockbound(N,Kc))+gain
        if B<r:
            return (n,k,N,K,Kc,B)
    return None

print("Local deletion maxima at K=128 (outward rounded):")
for d in range(6,13):
    U=deletion(d,128)
    print(d, "gain coefficient upper", (U*10**6).__ceil__(), "/10^6; threshold lower",
          (lo(F(1,d))*10**6).__floor__(), "/10^6")
for r in range(3,18):
    first=None
    for d in range(6,r*r):
        for n in range(d+1,r*r+1):
            for flag in (0,1):
                p=profile(r,d,n,flag)
                if p:
                    first=(r,d,flag,p)
                    break
            if first: break
        if first: break
    print("r",r,"first survivor",first)
    if first: break
```
