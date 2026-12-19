```python
from functools import lru_cache
from math import isqrt
import sympy as sp

k, t, r, h, v = sp.symbols("k t r h v")
z = k + 1 - 1/(k+2)
print("Spectral cap identity:", sp.factor((k+t)*(k+t-1) - k*t*(k+1)))
print("Sparse degree-loss slack:", sp.factor(1-r*r - (1-r)**2 - r*r*(1-r*r)))
print("Dense degree-loss slack, k=h+v:",
      sp.collect(sp.expand((4*k*k*h - h*(k-h) - k*(h+1)**2).subs(k,h+v)), v))
print("Bridge spectral slack:", sp.factor(z*(z-k)-k))

T = 1 << 112
@lru_cache(None)
def weight(product):
    lo = isqrt(T*T // product)
    return lo, lo + int(lo*lo*product != T*T)

def gap(k, a, b, e):
    s = a+b
    u = max(0, s-k)
    q = s-2*u
    x = (k-s+u, q, u)
    D = s+e
    edges = [(2*q, k*D), (4*u, (k+1)*D), (e, D*D)]
    for i, ni in enumerate(x):
        di = k-1+i
        edges.append((ni*(ni-1), di*di))
        for j in range(i):
            edges.append((2*ni*x[j], di*(k-1+j)))
    rl = rh = 0
    for count, prod in edges:
        if count:
            l, h = weight(prod)
            rl += count*l
            rh += count*h

    # For z=k+y/T>k, lambda_2+1>z iff
    # ((z-1+e)*z-q)*(z-k) < (a-b)^2.
    base = k*T
    c = (k-1+e)*T
    qT = q*T*T
    target = (a-b)**2*T**3
    lo, hi = 0, T
    assert ((c+hi)*(base+hi)-qT)*hi >= target
    while hi-lo > 1:
        y = (lo+hi)//2
        if ((c+y)*(base+y)-qT)*y < target:
            lo = y
        else:
            hi = y
    return rl-base-hi, rh-base-lo

def outward(pair, scale, multiplier=1):
    l, h = pair
    return l*scale*multiplier//T, -((-h*scale*multiplier)//T)

# At fixed (k,s,e), R and q are fixed, and the spectral test is
# monotone in |a-b|. Test the most imbalanced connected split.
profiles = splits = 0
other_above_bridge = True
for k in range(1, 129):
    bridge = gap(k,k,0,1)
    for s in range(1, 2*k+1):
        for e in (0,1):
            a = min(k, s if e else s-1)
            if a < (s+1)//2:
                continue
            b = s-a
            interval = gap(k,a,b,e)
            assert interval[0] > 0, (k,a,b,e,interval)
            profiles += 1
            splits += a-(s+1)//2+1
            if (s,e) != (k,1):
                other_above_bridge &= interval[0] > bridge[1]
print("Certified profiles, covered connected splits (a>=b):", profiles, splits)
print("Every other (s,e) profile strictly above the bridge:", other_above_bridge)

k = 2**20
for p,b,e in [(0,0,1), (0,1,0), (1,0,1), (0,1,1), (1,1,0), (2,1,1)]:
    g = gap(k,k-p,b,e)
    print("k,p,b,e:", (k,p,b,e),
          "10^15 * gap in", outward(g,10**15),
          "10^8 * (k+1) * gap in", outward(g,10**8,k+1))
```
