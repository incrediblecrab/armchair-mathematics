```python
from fractions import Fraction as F
from math import isqrt

# One certificate per (n,k) covering every s>=2 and every d.
# H is one half after cutting the middle edge or deleting the middle vertex.
# Write r=rho(H), a=its central attachment, h=|H|, and t=dist(a,hub).
# Interlacing after deleting a central vertex gives lambda_2(T)<=r.
# Rayleigh compression onto the half Perron vectors (and the middle vertex
# when present) gives g>=p(a)^2 for odd L and g>=2*p(a)^2/R for even L.
# Use R<=maximum degree=k+1 in the latter case.

D = 1024
def radius_ceiling(k):
    # H-hub has norm squared <=9/2: apart from isolated leaves it is a
    # subdivided claw or path. The vector 2^(-dist(v,graft_site)/2)
    # is a positive supersolution at 3/sqrt(2).
    # At most two vertices are at distance two from the hub. Lemma 4.4
    # gives (r^2-k-1)(r^2-9/2)<=2 whenever r^2>9/2.
    lo, hi = 2*D-1, (k+3)*D
    W = D*D
    while lo+1 < hi:
        m = (lo+hi)//2
        y = m*m
        if (2*y >= 9*W and y >= (k+1)*W
                and (2*y-9*W)*(y-(k+1)*W) >= 4*W*W):
            hi = m
        else:
            lo = m
    return hi

P = {}
for k in range(2, 98):
    u = radius_ceiling(k)
    a, b = 0, 1
    for t in range(100):
        P[k,t] = F(b, D**t)
        a,b = b,u*b-D*D*a

def lower(n,k,s):
    L = n-1-2*k-2*s
    t, h = (L-1)//2, n//2
    if k >= 4:
        # r^2>=k+1 by the induced star. Lemma 4.4 bounds hub mass.
        mass = 1/(2+F(4)/(k+1-F(9,2))**2)
    else:
        # If r>=2, some maximum is at the hub or the graft site:
        # degree-two maxima force equality along the path when r=2.
        mass = F(1,h)
    alpha2 = mass / P[k,t]**2   # path transfer (6.6), using U>=r, U>2
    if k == 2:
        # If r<2 instead, transfer at 2 over distance <=h-1 from a
        # to any maximum: p_{h-1}(2)=h.
        alpha2 = min(alpha2, F(1,h**3))
    return alpha2 * (1 if L%2 else F(2,k+1))

# Theorem 3.1 gives g(comet)^2 <= 1/B. Monotonicity of p_t(U) in t
# makes s=2 the weakest member of each (n,k) bound, independent of d.
failed = []
globalbest = None
tot = cert = 0
for n in range(21,200):
    B,j = max(((j-1)**(n-2*j-2),j) for j in range(3,(n-2)//2+1))
    rowfail = []
    rowbest = None
    for k in range(2,(n-8)//2+1):
        ratio2 = lower(n,k,2)**2 * B
        number = sum((n-2-2*k-2*s)//2 for s in range(2,(n-4-2*k)//2+1))
        tot += number
        if ratio2 > 1:
            cert += number
        else:
            rowfail.append(k)
            failed.append((n,k))
        rec = (ratio2,n,k,j)
        if rowbest is None or rec < rowbest:
            rowbest = rec
        if n>=46 and (globalbest is None or rec < globalbest):
            globalbest = rec
    if n in (21,30,40,45,46,50,60,75,100,150,199):
        r,_,k,j = rowbest
        print("n, worst k, comparison k, floor(100*certified ratio), unresolved k:",
              n,k,j,isqrt((10000*r.numerator)//r.denominator),rowfail)
print("certified placements/total:",cert,tot)
large = [(n,k) for n,k in failed if n>=46]
print("unresolved (n,k):",len(failed),"at n>=46:",len(large),
      "range:", (min(large),max(large)) if large else None)
print("unresolved counts by k, n>=46:", {k:sum(v==k for n,v in large) for k in sorted({v for n,v in large})})
r,n,k,j = globalbest
print("worst n>=46: n,k,j, floor(100*ratio):",n,k,j,isqrt(10000*r.numerator//r.denominator))
```
