```python
# Isolate the contribution of the proposed deletion bound: remove both
# auxiliary Perron-mass lemmas, retaining only the elementary 1/h fallback.
from functools import cache
from math import isqrt
from collections import Counter

Q, B, M = 1 << 14, 1 << 84, 1 << 220
S = Q * Q
gap_lower = (473520144383, 167414652560, 59190018047, 20926831569,
             7398752255, 2615853945, 924844031, 326981742)

def ceilroot(x):
    y = isqrt(x)
    return y + (y*y < x)

@cache
def path(x, d):
    a, b = 0, 1
    for _ in range(d):
        a, b = b, x*b-S*a
    return a, b

@cache
def broom(k, d):
    lo, hi = 2*Q, (isqrt(k+4)+2)*Q
    while hi-lo > 1:
        x = (lo+hi)//2
        a, b = path(x, d)
        if (x*x-k*S)*b-x*S*a < 0:
            lo = x
        else:
            hi = x
    return lo, hi

@cache
def residual(d, t):
    if d < 2:
        return t*S
    return min((d-1+t)*S, 2*S+ceilroot((t*t+4)*S*S))

@cache
def upper(b, d, t):
    if t == 0:
        return broom(b, d)[1]
    deg = (b-t+(d>0))*S
    s = residual(d, t)
    c = t+(d>=2)
    y = (deg+s+ceilroot((deg-s)**2+4*c*S*S)+1)//2
    return min(upper(b, d, t-1), ceilroot(y))

@cache
def limits(h, d, L, H):
    b = h-d-1
    return (max(2*Q+Q//162, broom(b-H, d)[0]),
            min(upper(b, d, L), (b-L+(d>0))*Q))

@cache
def mass(mode, h, d, t, lo, hi):
    diff = lo*lo-residual(d, t)
    v = max(M//h, M*diff//(2*lo*lo))
    if mode >= 1:
        v = max(v, M*lo*(lo-Q)//(2*Q*((h-1)*Q-lo)))
    if mode >= 2 and diff > 0:
        v = max(v, M*diff**2//(2*diff**2+2*(t+(d>=2))*S*S))
    return (v << (28*d))//path(hi, d)[1]**2

def check(n, U):
    assert U*Q < B
    target = U*U*M*M
    stats = Counter()
    survivors = [0, 0, 0]
    examples = []
    def visit(h, d, L, H, j, e, V, W):
        if H == W == 0 or (h == j and d == e and L > W):
            return
        a, b = limits(h, d, L, H)
        c, f = limits(j, e, V, W)
        if max(a,c) > min(b,f):
            stats['radius'] += 1
            return
        low, high = max(a,c)-1, min(b,f)+1
        def possible(mode, x, y):
            m = mass(mode,h,d,H,max(a,x),min(b,y))
            z = mass(mode,j,e,W,max(c,x),min(f,y))
            return m*z*B*B < target
        if not possible(0,low,high):
            stats['deletion mass'] += 1
            return
        if L < H or V < W:
            if H-L >= W-V:
                mid = (L+H)//2
                visit(h,d,L,mid,j,e,V,W)
                visit(h,d,mid+1,H,j,e,V,W)
            else:
                mid = (V+W)//2
                visit(h,d,L,H,j,e,V,mid)
                visit(h,d,L,H,j,e,mid+1,W)
            return
        start = max(2*Q,low)
        step = max(1,(high-start+15)//16)
        bands = [(x,min(high,x+step+1)) for x in range(start,high,step)]
        for mode in range(3):
            bands = [(x,y) for x,y in bands if possible(mode,x,y)]
            if not bands:
                if mode == 0:
                    stats['deletion mass in bands'] += 1
                break
            survivors[mode] += 1
            if mode == 0 and len(examples) < 3:
                examples.append(((h,d,L),(j,e,V)))
    for h in range(6,n//2+1):
        j = n-h
        for d in range(h):
            H = h-d-1+(d>0)-3
            if H < 0:
                continue
            for e in range(d if h == j else 0,j):
                W = j-e-1+(e>0)-3
                if W >= 0:
                    visit(h,d,0,H,j,e,0,W)
    print(n, 'positive survivors [deletion, +6.3, +4.4]:', survivors,
          'deletion-screen block counts:', dict(stats), 'examples:', examples,
          flush=True)

for n, L in enumerate(gap_lower, 50):
    check(n, L+3)
```
