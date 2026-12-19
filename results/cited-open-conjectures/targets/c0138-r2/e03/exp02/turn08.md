```python
from math import gcd, isqrt
import numpy as np

# Target the smaller linear block a=min(u,v), without bounding q.
# Write p+eps=B*b^4 for b=max(u,v), and h=(p^2+1)/w^4.
# Exactly R^4*p*(Bh)^9/a^36 =
# (1+eps/p)^9*(1+1/p^2)^5/(1-1/p^2)^4 < 2 for p>=16.
# Thus every hit with a<=4095 has p<2*4095^36. First exhaust small h
# throughout that height range; this supplies a uniform lower bound on h.
A, H, W = 4095, 64_000_000, 400_000_000
PC = 2*A**36
assert 17**9 * 257**5 < 2 * 16**11 * 255**4

prime = bytearray(b"\1")*(H+1)
prime[:2] = b"\0\0"
for l in range(2, isqrt(H)+1):
    if prime[l]:
        prime[l*l::l] = bytes((H-l*l)//l+1)
ok = bytearray(H+1)
for r in (1, 2, 5, 10):
    ok[r::16] = b"\1"*((H-r)//16+1)
for l in range(3, H+1, 4):
    if prime[l]:
        ok[l::l] = bytes(H//l)
del prime

# For nonsquare h, solutions of x^2-h*y^2=-1 are precisely the odd
# powers of the fundamental negative unit, if the first period is odd.
counts = [0]*5
largest = (0,)
outside = []
def negative_orbit(h, i):
    global largest
    a0 = isqrt(h)
    m, d, a = 0, 1, a0
    prev, x = 1, a0
    for _ in range(i):
        m = d*a-m
        d = (h-m*m)//d
        a = (a0+m)//d
        prev, x = x, a*x+prev
        if x > PC:
            return
    y = isqrt((x*x+1)//h)
    assert h*y*y == x*x+1
    counts[1] += 1
    # The square of this unit has real coefficient L; use its trace
    # recurrence to step along the negative-norm subsequence.
    trace = 4*x*x+2
    xp, yp = -x, y
    while x <= PC:
        counts[2] += 1
        if (y & 7) == 1:
            w = isqrt(y)
            if w > 1 and w*w == y:
                counts[3] += 1
                largest = max(largest, (w,x,h))
                if w > W:
                    counts[4] += 1
                    outside.append((x,h,w))
        xp, x = x, trace*x-xp
        yp, y = y, trace*y-yp

bits = PC.bit_length()
lg = np.array([max(0,t.bit_length()-1) for t in range(2*isqrt(H)+3)], dtype=np.int32)
step = 1 << 19
for start in range(0,H+1,step):
    ns = np.flatnonzero(np.frombuffer(ok, dtype=np.uint8, count=min(step,H+1-start),
                                      offset=start)).astype(np.int32)+start
    a0 = np.sqrt(ns).astype(np.int32)
    a0 += ((a0+1)**2 <= ns).astype(np.int32)
    a0 -= (a0*a0 > ns).astype(np.int32)
    assert np.all((a0*a0 <= ns) & (ns < (a0+1)**2))
    keep = a0*a0 != ns
    ns, a0 = ns[keep], a0[keep]
    counts[0] += len(ns)
    a = a0.copy()
    m = np.zeros_like(ns)
    d = np.ones_like(ns)
    L = lg[a].copy()
    i, f, g = 0, 1, 1
    while len(ns) and f <= PC:
        m = d*a-m
        d = (ns-m*m)//d
        keep = L < bits  # numerator >= product of the partial quotients >= 2^L
        if not (i & 1):
            for h in ns[keep & (d==1)].tolist():
                negative_orbit(h,i)
        keep &= d != 1
        ns,a0,m,d,L = (arr[keep] for arr in (ns,a0,m,d,L))
        a = (a0+m)//d
        L += lg[a]
        i += 1
        f,g = g,f+g

print("h cap", H, "p cap", PC)
print("nonsquare h, fundamental negative units in cap, solutions, odd square y>1, w>4e8:",
      counts)
print("largest (w,p,h):", largest)
print("outside earlier w range (p,h,w):", outside)
if not outside:
    print("Every hit with min(u,v)<=", A, "would require h >=", H+1)
    print("uniform p exclusion from h and w alone:", isqrt((H+1)*(W+1)**4-2))
```
