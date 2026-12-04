```python
from fractions import Fraction as Q
from math import ceil, floor, isqrt
from collections import Counter
from functools import lru_cache

# Build an independent cover of the ENTIRE low range, not just its seams.
# Each root represents one (n,m) stratum, with interval-valued L,delta,b.
# Stop at the first unresolved subbox of a root; never count it as covered.
S = 1 << 20
@lru_cache(maxsize=32768)
def sqrt_bounds(x):
    x = Q(x)
    k = isqrt(x.numerator*S*S // x.denominator)
    u = Q(k,S)
    return u, u if u*u == x else u+Q(1,S)

def balanced_ss(k, total):
    j,r = divmod(total,k)
    return (k-r)*j*j+r*(j+1)**2

def inspect(n,m,c,a,h,dl,dh,bl,bh):
    k = n-2
    # (n-1)delta+b <= 2m <= (n-1)b+delta.
    bh = min(bh,2*m-(n-1)*dl)
    bl = max(bl,ceil(Q(2*m-dh,n-1)),ceil(a))
    dh = min(dh,(2*m-bl)//(n-1))
    dl = max(dl,2*m-(n-1)*bh)
    if bh < bl or dh < dl:
        return "degrees", None
    h = min(h,Q(bh),sqrt_bounds(2*m-n+1)[1])
    vmin = ((c-dh)**2+(bl-c)**2)/n
    if dl == dh and bl == bh:
        vmin = Q(dl**2+bl**2+balanced_ss(k,2*m-dl-bl),n)-c*c
    # ||A1||^2/n=c^2+V <= L^2.
    a = max(a,sqrt_bounds(c*c+vmin)[0],sqrt_bounds(bl)[0])
    if a > h or n-1 <= 2*a or m >= h*(h+1):
        return "domain", None
    lo = max(Q(m)/h-1, sqrt_bounds(n-1)[0]-1, (a-1)/2,
             Q(n)*sqrt_bounds(dl*bh)[0]/(dl+bh)-1)
    assert lo > 0
    rad = k*(2*m*(n-1)-n*a*a)
    if rad < 0:
        return "trace", None
    hi = min(h,(-a+sqrt_bounds(rad)[1])/(n-1))
    if hi <= lo:
        return "trace", None
    vmax = min(h*h-c*c,(bh-c)*(c-dl),
               (Q(n*n,4)-(c+1-Q(n,2))**2-(lo+1)**2
                -(n-c-2-lo)**2/k)/2)
    if vmax < vmin:
        return "variance", None
    rho = Q(dl+bh)/(dl+bh+2*sqrt_bounds(dl*bh)[0])
    if n*n*rho <= 4*(c*c+vmin):
        return "compression", None
    if Q(n,2)-n*rho*vmax/(2*(c*c+vmax)) >= hi+1:
        return "Randic", None
    T = 2*m-a*a-lo*lo
    rad = k*T-(a+lo)**2
    if rad < 0:
        return "tail", None
    sA = min(sqrt_bounds(T)[1],(h+hi+sqrt_bounds((k-1)*rad)[1])/k)
    bh = min(bh,floor(h*sA))
    if bh < bl:
        return "maximum degree", None
    # For varying d in [dl,dh], use dl in the negative terms and dh
    # in the positive terms. mu is nonnegative for every actual graph.
    mu = min(Q(dh-1),Q(2*(m-n+1),dl),h-dl/h)
    if mu < 0:
        return "neighbourhood", None
    alpha = dh/lo
    def excludes(s):
        p = min(Q(1),(mu+alpha+s)/(lo+s))
        return lo*lo >= 4*dh*bh*p*p
    if excludes(sA):
        return "A-tail projection", None
    j = n-3
    U = 2*(m-dl)+2*alpha*mu+alpha*alpha-a*a-lo*lo
    zlo = max(Q(0),a+lo-alpha)
    rad = j*U-zlo*zlo
    if rad < 0:
        return "C trace", None
    sC = min(sA,sqrt_bounds(U)[1],
             (h+hi-dl/h+sqrt_bounds((j-1)*rad)[1])/j)
    if sC < 0 or excludes(sC):
        return "C-tail projection", None
    return None,(a,h,dl,dh,bl,bh)

leaves, splits = Counter(), Counter()
unresolved = []
roots = closed = 0
for n in range(2,111):
    low = Q(57,16) if n <= 10 else Q(1)
    high = min(Q(10),Q(n-1,2))
    if low >= high:
        continue
    for m in range(n-1,ceil(high*(high+1))):
        roots += 1
        c = Q(2*m,n)
        a0 = max(low,c,(sqrt_bounds(4*m+1)[0]-1)/2)
        todo = [(a0,high,1,floor(c),ceil(c),n-1)]
        while todo:
            box = todo.pop()
            rule, tightened = inspect(n,m,c,*box)
            if rule:
                leaves[rule] += 1
                continue
            a,h,dl,dh,bl,bh = tightened
            if h-a > Q(1,2):
                v = (a+h)/2
                todo.extend([(a,v,dl,dh,bl,bh),(v,h,dl,dh,bl,bh)])
                splits["coarse L"] += 1
            elif dl < dh:
                v = (dl+dh)//2
                todo.extend([(a,h,dl,v,bl,bh),(a,h,v+1,dh,bl,bh)])
                splits["delta"] += 1
            elif bl < bh:
                v = (bl+bh)//2
                todo.extend([(a,h,dl,dh,bl,v),(a,h,dl,dh,v+1,bh)])
                splits["b"] += 1
            elif h-a > Q(1,256):
                v = (a+h)/2
                todo.extend([(a,v,dl,dh,bl,bh),(v,h,dl,dh,bl,bh)])
                splits["fine L"] += 1
            else:
                unresolved.append((n,m,dl,bl,a,h))
                break
        else:
            closed += 1

assert roots == 4598 and closed+len(unresolved) == roots
if not unresolved:
    assert sum(leaves.values()) == roots+sum(splits.values())
print("Independent [1,10] cover outside joint residue: roots", roots,
      "fully rejected", closed, "unresolved", len(unresolved))
print("Splits:", dict(splits), "rejecting leaves:", dict(leaves))
print("Unresolved roots by order:", dict(Counter(x[0] for x in unresolved)))
print("First eight unresolved boxes (parameters, not graphs):", unresolved[:8])
```
