```python
from fractions import Fraction as Q
from math import ceil, floor, isqrt
from collections import Counter

# Independent root-cover check at the joint-residue corner. Cover the entire
# n<=10, L>57/16 arm, AND n>=11 from L=1 through 57/16+1/256.
# Do not assume the finite graph census even when m<=16.
cut = Q(57,16)
scale = 65536
def sqrt_lo(x):
    x = Q(x)
    return Q(isqrt(x.numerator*scale**2 // x.denominator), scale)
def sqrt_hi(x):
    u = sqrt_lo(x)
    return u if u*u == x else u+Q(1,scale)

def roots():
    for label, low, high, n0, n1 in [
        ("small-n arm", cut, Q(9,2), 2, 10),
        ("large-n corner", Q(1), cut+Q(1,256), 11, ceil((cut+Q(1,256))*(cut+1+Q(1,256)))),
    ]:
        for n in range(n0,n1+1):
            h = min(high, Q(n-1,2))
            if h <= low:
                continue
            for m in range(n-1, ceil(h*(h+1))):
                yield label,n,m,low,h

def reject(n,m,d,b,a,h):
    # All real cells are CLOSED; the strict necessary conditions may
    # reject an entire closed cell, including an inadmissible endpoint.
    k = n-2
    c = Q(2*m,n)
    if n-1 <= 2*a or m >= h*(h+1) or c > h or b < a:
        return "domain"
    h = min(h,Q(b))
    a = max(a,c)
    residual = 2*m-d-b
    if not k*d <= residual <= k*b:
        return "degree sum"
    j,r = divmod(residual,k)
    vmin = Q(d*d+b*b+(k-r)*j*j+r*(j+1)**2,n)-c*c
    lo = max(Q(m)/h-1, sqrt_lo(n-1)-1, (a-1)/2,
             Q(n)*sqrt_lo(d*b)/(d+b)-1)
    assert lo > 0
    rad = k*(2*m*(n-1)-n*a*a)
    if rad < 0:
        return "trace"
    hi = min(h,(-a+sqrt_hi(rad))/(n-1))
    if hi <= lo:
        return "trace"
    vmax = min(h*h-c*c, (b-c)*(c-d),
               (Q(n*n,4)-(c+1-Q(n,2))**2-(lo+1)**2
                -(n-c-2-lo)**2/k)/2)
    if vmax < vmin:
        return "variance"
    rho = Q(d+b)/(d+b+2*sqrt_lo(d*b))
    if n*n*rho <= 4*(c*c+vmin):
        return "compression"
    if Q(n,2)-n*rho*vmax/(2*(c*c+vmax)) >= hi+1:
        return "Randic"
    # With tail sum -(L+t) and tail square sum T, a tail eigenvalue
    # is >= -(L+t+sqrt((k-1)*(k*T-(L+t)^2)))/k, by Cauchy-Schwarz
    # on the OTHER k-1 entries. Interlacing and C>=B carry this to C.
    T = 2*m-a*a-lo*lo
    rad = k*T-(a+lo)**2
    if rad < 0:
        return "tail"
    s = min(sqrt_hi(T),(h+hi+sqrt_hi((k-1)*rad))/k)
    # P is a top-two plane of C; on its complement C>=-sI.
    # (lo+s)||Pw||^2 <= w^TCw+s <= d-1+d/lo+s.
    p = min(Q(1),(d-1+d/lo+s)/(lo+s))
    if lo*lo >= 4*d*b*p*p:
        return "projection" if lo*lo < 4*d*b else "unprojected deletion"
    return None

stats = {}
for label,n,m,low,high in roots():
    st = stats.setdefault(label, dict(strata=set(), roots=0, splits=0, leaves=Counter(), unresolved=[]))
    st["strata"].add((n,m))
    c = Q(2*m,n)
    for d in range(1,floor(c)+1):
        for b in range(ceil(c),n):
            st["roots"] += 1
            todo = [(low,high,0)]
            witness = None
            while todo:
                a,h,depth = todo.pop()
                reason = reject(n,m,d,b,a,h)
                if reason:
                    st["leaves"][reason] += 1
                elif depth < 9:
                    mid = (a+h)/2
                    todo.extend(((a,mid,depth+1),(mid,h,depth+1)))
                    st["splits"] += 1
                else:
                    st["leaves"]["unresolved"] += 1
                    if witness is None:
                        witness = (n,m,d,b,a,h)
            if witness is not None:
                st["unresolved"].append(witness)

for label,st in stats.items():
    assert sum(st["leaves"].values()) == st["roots"]+st["splits"]
    print(label, "distinct (n,m):", len(st["strata"]), "degree roots:", st["roots"],
          "splits:", st["splits"], "leaves:", dict(st["leaves"]))
    print("Integer strata with any unresolved cell:", sorted({v[:2] for v in st["unresolved"]}))
    print("First unresolved boxes, not graphs:", st["unresolved"][:3])
```
