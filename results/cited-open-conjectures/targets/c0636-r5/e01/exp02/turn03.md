```python
from fractions import Fraction
from functools import cache

m = 305
J = [*range(1, m + 1), 2*m - 1, 3*m - 1]
D = 5*m*m - 5*m + 4
T = D // 2

@cache
def point(lam):
    def qualifies(h, r):
        return h*(h-1)**(5*r) <= lam*h**(5*r)

    lo, hi = 2, 4
    while qualifies(hi, m-5):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if qualifies(mid, m-5):
            lo = mid
        else:
            hi = mid
    h = hi
    assert qualifies(h, m) and not qualifies(h, m-5)
    scale = 1 << 64
    terms = []
    for j in J:
        p = (h-1)**j
        terms.append((j*p, h**j-p))
    lower = sum(scale*u//v for u, v in terms)
    t = lower//scale
    if lower + len(J) > (t+1)*scale:
        t = sum(Fraction(u, v) for u, v in terms).__floor__()
    return h, t

# With m fixed, both the selected h and its saddle degree are
# nondecreasing in lambda. Find the last integer lambda in the first half.
lo, hi = 128, 256
assert point(lo)[1] <= T < point(hi)[1]
while hi-lo > 1:
    mid = (hi+lo)//2
    if point(mid)[1] <= T:
        lo = mid
    else:
        hi = mid
print("D, T, last lambda, point, next lambda, point:",
      D, T, lo, point(lo), hi, point(hi), flush=True)

def products():
    minus = [1, -2, 1] + [0]*(T-2)
    for j in J:
        for i in range(j, T+1):
            minus[i] += minus[i-j]
    plus = minus.copy()
    for d in range(5*m+1, 6*m+1):
        for i in range(T, d-1, -1):
            minus[i] -= minus[i-d]
            plus[i] += plus[i-d]
    return minus, plus

minus, plus = products()
print("negative (degree, coefficient) through T:",
      [(i, c) for i, c in enumerate(minus) if c < 0])
print("zero degrees through T:", [i for i, c in enumerate(minus) if c == 0])
h, t = point(lo)
C, S = minus[t], plus[t]
assert (S+C)%2 == 0
E, O = (S+C)//2, (S-C)//2
print("lambda, h, n, t:", lo, h, m//5, t)
print("even:", E)
print("odd:", O)
print("coefficient:", C)
if C > 0 and E > 0:
    d = 0
    while 10**d*C < 100000*E:
        d += 1
    print("d, floor(10^d * coefficient/even):", d, 10**d*C//E)
```
