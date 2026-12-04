```python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache

S = 1 << 320

class I:
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi
    def __add__(a, b):
        b = box(b)
        return I(a.lo + b.lo, a.hi + b.hi)
    __radd__ = __add__
    def __neg__(a):
        return I(-a.hi, -a.lo)
    def __sub__(a, b):
        return a + (-box(b))
    def __rsub__(a, b):
        return box(b) + (-a)
    def __mul__(a, b):
        b = box(b)
        p = (a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi)
        return I(min(p)//S, -((-max(p))//S))
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = box(b)
        assert b.lo > 0
        return a * I(S*S//b.hi, -((-S*S)//b.lo))
    def __rtruediv__(a, b):
        return box(b) / a
    def __abs__(a):
        return I(0 if a.lo <= 0 <= a.hi else min(abs(a.lo), abs(a.hi)),
                 max(abs(a.lo), abs(a.hi)))
    def sq(a):
        u = abs(a)
        return I(u.lo*u.lo//S, -((-u.hi*u.hi)//S))
    def sqrt(a):
        assert a.lo >= 0
        return I(isqrt(a.lo*S), isqrt(a.hi*S) + 1)

def box(q):
    if isinstance(q, I):
        return q
    if isinstance(q, int):
        return I(q*S, q*S)
    return I(q.numerator*S//q.denominator, -((-q.numerator*S)//q.denominator))

def atan_inv(n):
    p = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(80))
    return I(box(p).lo, box(p + F(1, 161*n**161)).hi)

pi = 16*atan_inv(5) - 4*atan_inv(239)

@lru_cache(None)
def cot_pos(k, L):
    h = pi*k/(2*L)
    h2 = h.sq()
    v, w = h, box(1)
    sn, cs = v, w
    for j in range(1, 51):
        v = -(v*h2)/((2*j)*(2*j+1))
        w = -(w*h2)/((2*j-1)*(2*j))
        sn, cs = sn+v, cs+w
    # The first omitted terms have negative sign; h<2, and
    # 2^102/102! and 2^103/103! are both below one fixed-point unit.
    return I(cs.lo-1, cs.hi) / I(sn.lo-1, sn.hi)

def slopes(L):
    xs = []
    for i in range(L):
        k = (1 + (L-1)*i) % (2*L)
        xs.append(box(0) if k == L else
                  cot_pos(k,L) if k < L else -cot_pos(2*L-k,L))
    return xs

def excess(L, xs, tilt):
    t = box(tilt)
    t2, K, beta = t.sq(), L+1, 4*L+2
    q = t2/4
    ds = [1+q*x.sq() for x in xs]
    h = K*(1-q)/(1+q) + sum(2/d-1 for d in ds)
    ye = t/(1+q)
    # The two hub columns give (h, +/-ye); symmetry cancels B.
    rh = (h.sq() + t2*ye.sq()).sqrt()
    A = 2*h.sq()/rh
    C = 2*ye.sq()/rh + 2*K/(1+q)
    for i,x in enumerate(xs):
        j = (i+1) % L
        y = xs[j]
        a, b = (x+y)/2, 1-q*x*y
        aa, bb = a.sq(), b.sq()
        f = abs(x-y)/(ds[i]*ds[j]*(aa+bb).sqrt())
        A, C = A+t2*f*aa, C+f*bb
    return ((A-beta)*(A+beta) + t2*C.sq())/t2

def milli(z):
    return (z.lo*1000//S, -((-z.hi*1000)//S))

cs = sorted({F(b)*F(2)**e for b in (1, F(3,2)) for e in range(-4, 5)})
total = neg = 0
print("Integer enclosures [lo,hi] for 1000*Delta/t^2")
for L in (5,7,9,15,31,63,127,255,511):
    xs = slopes(L)
    vals = {c: excess(L,xs,c/L) for c in cs if c <= L}
    total += len(vals)
    neg += sum(z.hi < 0 for z in vals.values())
    best = max(vals, key=lambda c: vals[c].hi)
    print("L", L, "c=1/4,1,4:", [milli(vals[F(c)]) for c in (F(1,4),1,4)],
          "largest upper at c:", str(best), milli(vals[best]),
          "t=L^-6:", milli(excess(L,xs,F(1,L**6))), flush=True)
    for c,z in vals.items():
        if z.hi >= 0:
            print("RECHECK", L, c, "exact endpoints of Delta/t^2:", z.lo, z.hi, "over", S)
print("strictly negative / tested at t=c/L:", neg, total)
```
