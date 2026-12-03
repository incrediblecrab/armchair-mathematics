```python
from itertools import chain
from operator import add, sub
from mpmath import mp, iv

mp.dps = iv.dps = 50

def target(m):
    H = 5*m*mp.pi/mp.sqrt(6)
    t = int((H/mp.lambertw(mp.mpf(5*m)/4))**2)
    # Certify the floor using monotonicity of u*exp(u), without interval Lambert W.
    H = 5*m*iv.pi/iv.sqrt(6)
    z = iv.mpf(5*m)/4
    u, v = H/iv.sqrt(t), H/iv.sqrt(t+1)
    assert v*iv.exp(v) < z and z < u*iv.exp(u)
    assert 2 <= t <= (5*m*m-5*m+4)//2
    return t

def box_product(p, m, op):
    # Descending blocks preserve the old coefficients for each factor.
    for d in range(5*m+1, 6*m+1):
        for hi in range(len(p), d, -4096):
            lo = max(d, hi-4096)
            p[lo:hi] = map(op, p[lo:hi], p[lo-d:hi-d])
    return p[-1]

for m in (305, 350, 400):
    t = target(m)
    # Cancel one (1-q) against the i=1 Gaussian denominator factor.
    p = [1, -1] + [0]*(t-1)
    for d in chain(range(2, m+1), (2*m-1, 3*m-1)):
        for k in range(d, t+1):
            p[k] += p[k-d]
    B0 = p[t]
    B1 = sum(p[t-d] for d in range(5*m+1, 6*m+1))
    signed = box_product(p.copy(), m, sub)
    unsigned = box_product(p, m, add)
    del p
    assert (unsigned-signed) % 2 == 0
    even, odd = (unsigned+signed)//2, (unsigned-signed)//2
    print("n =", m//5, "m =", m, "t =", t, flush=True)
    print("exact coefficient =", signed, flush=True)
    print("floor(B1/B0) =", B1//B0,
          "floor(even/abs(even-odd)) =", even//abs(signed) if signed else "infinite",
          flush=True)
```
