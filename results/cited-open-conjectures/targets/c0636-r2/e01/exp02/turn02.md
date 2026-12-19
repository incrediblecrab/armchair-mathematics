```python
from itertools import chain
from math import isqrt
from operator import add, sub
from mpmath import mp, iv

mp.dps = iv.dps = 60
m = 610
z = mp.mpf(5*m)/4
t = int((5*m*mp.pi/(mp.sqrt(6)*mp.lambertw(z)))**2)
H = 5*m*iv.pi/iv.sqrt(6)
u, v = H/iv.sqrt(t), H/iv.sqrt(t+1)
assert v*iv.exp(v) < iv.mpf(5*m)/4 < u*iv.exp(u)
assert 2 <= t <= (5*m*m-5*m+4)//2
jmax = (isqrt((10*m+1)**2 + 8*t) - (10*m+1))//2

def unboxed(m, t):
    p = [1, -1] + [0]*(t-1)
    for d in chain(range(2, m+1), (2*m-1, 3*m-1)):
        if d < 64:
            for k in range(d, t+1):
                p[k] += p[k-d]
        else:
            for lo in range(d, t+1, d):
                hi = min(lo+d, t+1)
                p[lo:hi] = map(add, p[lo:hi], p[lo-d:hi-d])
    return p

def box(p, m, op):
    for d in range(5*m+1, 6*m+1):
        for hi in range(len(p), d, -4096):
            lo = max(d, hi-4096)
            p[lo:hi] = map(op, p[lo:hi], p[lo-d:hi-d])
    return p[-1]

print("n, m, certified t, highest contributing rank allowed by degree:",
      m//5, m, t, jmax, flush=True)
p = unboxed(m, t)
B0 = p[t]
B1 = sum(p[t-d] for d in range(5*m+1, 6*m+1))
print("floor(B1/B0):", B1//B0, flush=True)
signed = box(p.copy(), m, sub)
print("exact coefficient:", signed, flush=True)
unsigned = box(p, m, add)
assert (unsigned-signed) % 2 == 0
even = (unsigned+signed)//2
print("floor(even/abs(even-odd)):",
      even//abs(signed) if signed else "infinite", flush=True)
```
