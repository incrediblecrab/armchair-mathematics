```python
from functools import lru_cache
from math import isqrt, sqrt
from collections import Counter

# Irregular page cores: arbitrary simple bipartite base with part sizes h <= p,
# minimum degree 2. Each page can meet ANY subset of the h hubs. No limit on
# identical pages, signs, or rung locations. Private leaves may select individual
# sheets. Test parameter cells analytically; negative bounds are not hits.
Q = 10**12

@lru_cache(None)
def unit(x):
    return isqrt(Q*Q//x)  # certified downward rounding for Q/sqrt(x)

@lru_cache(None)
def page(i, d):
    # The opposite part has base maximum degree d. Count both sheet copies'
    # incident non-rung edges and, if present, this page's rung, exactly once.
    return min(2*i*unit(i*(d+1)),
               2*i*unit((i+1)*(d+1)) + Q//(i+1))

@lru_cache(None)
def line(k,d):
    v = page(2,d)
    slope = min(((page(i,d)-v)//(i-2) for i in range(3,k+1)),default=0)
    assert slope >= 0
    return v,slope

def side(n,k,d,m):
    v,s = line(k,d)
    # Reserve one vertex of the attained maximum k, use the affine minorant
    # for the others. Sum of base degrees on this side is m.
    return page(k,d)+(n-1)*v+(m-k-2*(n-1))*s

# Radius upper certificates:
# Ignore rungs if the lift stays connected. On the 2h copied hubs, join any
# sharing a page; the resulting connected graph has edges of real length 2.
# A spanning tree, with links expanded, has diameter <=2*(2h-1). Its center
# reaches all hubs in <=2h-1 and all pages in <=2h. If disconnected before
# rungs, choose a rung center: radius <=base diameter+1 <=2h-1. Indeed a
# page-page geodesic cannot use all h hubs, since its first page has a second
# neighbor; hub-page geodesics likewise cannot use all h hubs.
#
# Improved bound: choose a k-neighbor page. Its two copies give two disjoint
# k-hub stars. Contract each star to one node alongside the 2h-2k other hubs.
# Link these 2h-2k+2 nodes by a tree of links of length 2. If a rung is needed
# for connectivity, just one link may instead have length <=3 (via a runged
# page, or length 1 via a runged hub). Expand both stars, internal diameter 2.
# The resulting abstract tree maps into the lift, contains all hubs in its
# image, and has diameter <=2*(2h-2k+1)+1+4. Its center reaches all pages
# within 2*(h-k)+5. Interchange the parts for an independent bound.
# One layer of private leaves increases radius by at most one and increases R.
def radius_bound(h,p,k,d):
    return min(2*h, 2*(h-k)+5, 2*(p-d)+5)

print("Each cell is (h,p,attained max page degree k,attained max hub degree d).")
print("Small base ranks already excluded: <=14 bare, <=10 with leaves.")
print("Margins scaled by",Q,"; neg means unresolved, never a counterexample.")
for h in range(2,17):
    # For p>=h and any i<=h, the per-page bound is >=2*sqrt(i/(p+1)):
    # 2*(i+1)*(sqrt(i)-i/sqrt(i+1))=2*sqrt(i)/(1+sqrt(i/(i+1)))
    # <=sqrt(i+1)<=sqrt(p+1). Thus R>=2p*sqrt(2/(p+1)), increasing in p.
    pstop = h
    while 8*pstop*pstop < (2*h+1)**2*(pstop+1):
        pstop += 1
    counts, weak = Counter(), [None,None]
    for p in range(h,pstop):
        for k in range(2,h+1):
            for d in range(2,p+1):
                mmax = min(p*k,h*d)
                rmax = radius_bound(h,p,k,d)
                for leaves,rankfloor in ((0,15),(1,11)):
                    m = max(p*2+k-2,h*2+d-2,h+p+rankfloor-1)
                    if m > mmax:
                        continue
                    lb = max(side(p,k,d,m),side(h,d,k,m))
                    g = lb-(rmax+leaves)*Q
                    counts[leaves,"tested"] += 1
                    counts[leaves,"open"] += (g<0)
                    rec = (g,p,k,d,m,rmax+leaves)
                    if weak[leaves] is None or rec<weak[leaves]:
                        weak[leaves] = rec
    print("h",h,"all p >=",pstop,"safe; finite cells [tested,unresolved] bare/leaves",
          [(counts[i,"tested"],counts[i,"open"]) for i in (0,1)],
          "weakest (scaled margin,p,k,d,min edges,radius cap)",weak)
```
