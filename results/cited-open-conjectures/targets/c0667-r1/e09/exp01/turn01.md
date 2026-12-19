```python
from functools import lru_cache as cache0
from math import isqrt
from collections import Counter
cache = cache0(None)
B, Q, M = 1 << 84, 1 << 14, 1 << 220
Q2 = Q*Q

def csqrt(x):
    return isqrt(x) + (isqrt(x)**2 != x)

# Number of adjacency eigenvalues strictly above a/B > 0.
# Eliminate the pendant leaves (positive pivots), then take sign variations.
def rank(a, k, l, j):
    aa, bb = a*a, B*B
    sub = aa*bb
    prev, cur = 1, aa-k*bb
    last, v = 1, 0
    for i in range(1, l+1):
        if cur:
            sign = 1 if cur > 0 else -1
            v += (sign != last)
            last = sign
        if i < l:
            prev, cur = cur, (aa-(j*bb if i == l-1 else 0))*cur-sub*prev
    return v

@cache
def gap(k, l, j):
    if k > j:
        return gap(j, l, k)
    floors = []
    for order in (1, 2):
        lo, hi = 0, 8*B
        while hi-lo > 1:
            mid = (lo+hi)//2
            if rank(mid,k,l,j) >= order:
                lo = mid
            else:
                hi = mid
        floors.append(lo)
    z = floors[0]-floors[1]
    return z-1, z+1

# P[d] = S**d * U_d(a/(2*S)). Z[d] below has scaling S**(d+2).
@cache
def pathpair(a, S, d):
    prev, cur = 0, 1
    for _ in range(d):
        prev, cur = cur, a*cur-S*S*prev
    return prev, cur

def Z(a,S,k,d):
    if d == -1:
        return a
    u,v = pathpair(a,S,d)
    return (a*a-k*S*S)*v - a*S*S*u

@cache
def broom(k,d,S):
    # Outward interval, clipped below at 2; upper bound valid even for r<=2.
    lo, hi = 2*S, (isqrt(k+4)+2)*S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if Z(mid,S,k,d) < 0:
            lo = mid
        else:
            hi = mid
    return lo,hi

@cache
def residual(d,t):
    # Upper bound on Q^2 rho(H-p)^2. The remaining handle has d vertices.
    if d < 2:
        return t*Q2
    return min((d-1+t)*Q2, 2*Q2+csqrt((t*t+4)*Q2*Q2))

@cache
def rup(b,d,t):
    if not t:
        return broom(b,d,Q)[1]
    # Keep any t misplaced edges, move all other misplaced children to p.
    # This does not lower the original Perron Rayleigh quotient. Apply 4.4
    # to the resulting tree (its p need no longer be a Perron maximum).
    deg = (b-t+(d>0))*Q2
    s2 = residual(d,t)
    c = t+(d>=2)
    y = (deg+s2+csqrt((deg-s2)**2+4*c*Q2*Q2)+1)//2
    return min(rup(b,d,t-1), csqrt(y))

@cache
def limits(h,d,L,H):
    b = h-d-1
    lo = max((2*Q+Q//162), broom(b-H,d,Q)[0])
    hi = min(rup(b,d,L), (b-L+(d>0))*Q)
    return lo,hi

@cache
def mass(h,d,H,lo,hi):
    # Certified floor lower bound in units 1/M for the squared root mass.
    s2 = residual(d,H)
    e = lo*lo-s2
    v = max(M//h, M*lo*(lo-Q)//(2*Q*((h-1)*Q-lo)))
    if e > 0:
        v = max(v, M*e//(2*lo*lo),
                M*e*e//(2*e*e+2*(H+(d>=2))*Q2*Q2))
    den = pathpair(hi,Q,d)[1]
    return (v << (28*d))//(den*den)

def run(n):
    gl, gu = gap(9,n-18,9)
    U = gu+1
    target = U*U*M*M
    stats = Counter()
    pos = []
    exact = {}
    def visit(h,d,L,H,j,e,V,W):
        if h==j and d==e and L>W:
            return
        lo1,hi1 = limits(h,d,L,H)
        lo2,hi2 = limits(j,e,V,W)
        if lo1>hi1 or lo2>hi2 or max(lo1,lo2)>min(hi1,hi2):
            stats['radius blocks']+=1
            return
        # A separation of one Q tick already exceeds U/B.
        low, high = max(lo1,lo2)-1, min(hi1,hi2)+1
        def passes(a,b):
            m1=mass(h,d,H,max(lo1,a),min(hi1,b))
            m2=mass(j,e,W,max(lo2,a),min(hi2,b))
            return (m1*m2)*B*B < target
        if not passes(low,high):
            stats['mass blocks']+=1
            return
        if L<H or V<W:
            if H-L>=W-V:
                mid=(L+H)//2
                visit(h,d,L,mid,j,e,V,W)
                visit(h,d,mid+1,H,j,e,V,W)
            else:
                mid=(V+W)//2
                visit(h,d,L,H,j,e,V,mid)
                visit(h,d,L,H,j,e,mid+1,W)
            return
        # Partition possible min(r1,r2); allow the other radius one extra tick.
        start,end=max(2*Q,low),high
        step=max(1,(end-start+15)//16)
        if not any(passes(a,min(end,a+step+1)) for a in range(start,end,step)):
            stats['band blocks']+=1
            return
        k, m = h-d-1, j-e-1
        if L or V:
            pos.append(((h,d,L),(j,e,V)))
            return
        # Test the exact join at an outward rational upper bound for min(r_i)+U/B.
        ra=broom(k,d,B); rb=broom(m,e,B)
        if max(ra[0],rb[0]) >= min(ra[1],rb[1])+U:
            stats['broom separation']+=1
            return
        x=min(ra[1],rb[1])+U
        za,zb=Z(x,B,k,d),Z(x,B,m,e)
        if min(za,zb)<=0 or za*zb<=B*B*Z(x,B,k,d-1)*Z(x,B,m,e-1):
            stats['broom resolvent']+=1
            return
        key=(min(k,m),d+e+2,max(k,m))
        exact[key]=exact.get(key,0)+1
    for h in range(6,n//2+1):
        j=n-h
        for d in range(h):
            H=h-d-1+(d>0)-3
            if H<0:
                continue
            for e in range(d if j==h else 0,j):
                W=j-e-1+(e>0)-3
                if W>=0:
                    visit(h,d,0,H,j,e,0,W)
    others = [(gap(k,n-2*k,k)[0],k) for k in range((n-2)//2+1) if k!=9]
    print('n',n,'2^84 gap interval',(gl,gu),'next comet lower,k',min(others),
          'broom ranked (k,l,j): (cuts,gap interval)',
          {k:(v,gap(*k)) for k,v in sorted(exact.items())},flush=True)
    print('block/cut rejections',dict(stats),'positive survivors',len(pos),
          'defect counts',dict(Counter(tuple(sorted((a[2],b[2]))) for a,b in pos)),
          'surviving (order,distance,misplaced) pairs',pos[:40],flush=True)

for n in range(50,58):
    run(n)
```
