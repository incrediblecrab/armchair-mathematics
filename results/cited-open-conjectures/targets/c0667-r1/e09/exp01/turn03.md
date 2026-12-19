```python
# Check whether the deletion-only survivors could all be artifacts of coarse
# radius bounds. Use identical limbs, so the separation is exactly zero.
from fractions import Fraction as F
from functools import cache

S, B = 1 << 112, 1 << 84
L = {50: 473520144383, 52: 59190018047, 54: 7398752255, 56: 924844031}

def path(x, d):
    a, b = 0, 1
    for _ in range(d):
        a, b = b, x*b-a
    return b

def above_path(x, d):
    a, b = 0, 1
    last, v = 1, 0
    for _ in range(d):
        a, b = b, x*b-a
        if b:
            sign = 1 if b > 0 else -1
            v += (sign != last)
            last = sign
    return v > 0

def isolate(lo, hi, below):
    assert below(F(lo,S)) and not below(F(hi,S))
    while hi-lo > 1:
        m = (lo+hi)//2
        if below(F(m,S)):
            lo = m
        else:
            hi = m
    return F(lo,S), F(hi,S)

def scaled_interval(lo, hi, scale=1000):
    return int(lo*scale), -((-hi*scale)//1)

for n, g in L.items():
    # Path v0,...,vD with 9 leaves at vD. Join v0 on the first copy
    # to v1 on the second. Deleting the hub leaves P_D plus isolates.
    D = n//2-10
    rl,rh = isolate(2*S,4*S,lambda x: (x*x-9)*path(x,D)-x*path(x,D-1)<0)
    sl,sh = isolate(0,2*S,lambda x: above_path(x,D))
    gl,gh = F(g,B),F(g+2,B)
    # Exact transfer is stronger than the proposed Chebyshev inequality:
    # f(v0)=f(vD)/P_D(r) and f(v1)=r*f(v0).
    dl = rl*(1-(sh/rl)**2)/(2*path(rh,D)**2)
    dh = rh*(1-(sl/rh)**2)/(2*path(rl,D)**2)
    # Lemma 4.4 instead, using only the ordinary Chebyshev transfer on
    # each side, without exploiting the extra pendant neighbor at v1.
    e = rl*rl-sh*sh
    assert e > 0
    ml = 1/((2+2/e**2)*path(rh,D)*path(rh,D-1))
    u = F(g+3,B)
    assert dh < gl and ml > u
    print(n, 'handle edges', D, '1000 * deletion coupling / comet gap in',
          scaled_interval(dl/gh,dh/gl),
          '1000 * Schur coupling / strict cutoff >=', int(1000*ml/u))
```
