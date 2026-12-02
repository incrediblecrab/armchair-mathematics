```python
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from sympy import Poly, Rational, primerange, symbols

# D_{-a,b}(x)=D_{a,b}(-x). First test the necessary condition
# Phi_n(t)+Phi_m(t)=0 at an INSIDE root t of each template.
Q = 1 << 64
ONE = ((Q, Q), (0, 0))
x = symbols("x")

def ceildiv(n, d):
    return -((-n) // d)

def neg(A):
    return -A[1], -A[0]

def add(A, B):
    return A[0]+B[0], A[1]+B[1]

def mul(A, B):
    v = [a*b for a in A for b in B]
    return min(v)//Q, ceildiv(max(v), Q)

def cmul(z, w):
    a, b = z
    c, d = w
    return add(mul(a,c), neg(mul(b,d))), add(mul(a,d), mul(b,c))

def cinv(z):
    a, b = z
    lo, hi = add(mul(a,a), mul(b,b))
    assert lo > 0
    inv = Q*Q//hi, ceildiv(Q*Q,lo)
    return mul(a,inv), mul(neg(b),inv)

def normup(z):
    a, b = (max(map(abs, I)) for I in z)
    return isqrt(a*a+b*b)+1

def rootbox(A, b):
    D = Poly(x**4+A*x**3+b*x*x-A*x+1, x)
    _, roots = D.intervals(all=True, eps=Rational(1, 16*Q))
    for (lo, hi), mult in roots:
        xl, yl = lo.as_real_imag()
        xr, yr = hi.as_real_imag()
        if xl > 0 and yl > 0 and xr*xr+yr*yr < 1:
            return tuple((int((l*Q).floor()), int((h*Q).ceiling()))
                         for l,h in [(xl,xr),(yl,yr)])
    raise ValueError("No isolated root in requested region")

def prefixes(K):
    yield (0, (), 0), ()  # L=k/rad(k)>K
    for L in range(1, K+1):
        ps = list(primerange(2, K//L+1))
        optional = [p for p in ps if L % p]
        for bits in product((False,True), repeat=len(optional)):
            selected = tuple(sorted([p for p in ps if not L % p] +
                                    [p for p,y in zip(optional,bits) if y]))
            ds = [(1,1)]
            for p in selected:
                ds += [(p*d,-s) for d,s in ds if p*d*L <= K]
            for sign in (-1,1):
                yield (L,selected,sign), tuple((L*d,sign*s) for d,s in ds)

def test(t, K):
    r = F(ceildiv(1000*normup(t),Q),1000)
    assert r < 1
    H = r**(K+1)/(1-r)
    assert H < 1
    # The absolute sum of the nonconstant terms of any omitted product
    # is <= prod_{j>K}(1-r^j)^(-1)-1 <= H/(1-H).
    E = H/(1-H)
    factors = {}
    power = ONE
    for j in range(1,K+1):
        power = cmul(power,t)
        v = add(ONE[0],neg(power[0])), neg(power[1])
        factors[j,1], factors[j,-1] = v,cinv(v)
    boxes, ids = [], []
    for label, terms in prefixes(K):
        v = ONE
        for term in terms:
            v = cmul(v,factors[term])
        err = ceildiv(normup(v)*E.numerator,E.denominator)
        boxes.append(tuple((l-err,h+err) for l,h in v))
        ids.append(label)

    def linear_min(u,v):
        return min(u*re[0]+v*im[0 if v>=0 else 1] for re,im in boxes)

    print("K, prefixes, rho_upper, relative_tail_upper_ppm =", K,len(ids),r,
          ceildiv(10**6*E.numerator,E.denominator))
    for u,v in [(1,0)]+[(u,v) for u in range(1,9) for v in range(-8,9)
                         if v and gcd(u,abs(v))==1]:
        h = linear_min(u,v)
        if h>0:
            print("ALL INDICES EXCLUDED: min(u Re Phi + v Im Phi) >=",
                  F(h,Q), "for (u,v) =", (u,v), flush=True)
            return True

    count, sample = 0, []
    for i,((a,b),(c,d)) in enumerate(boxes):
        for j in range(i,len(boxes)):
            (e,f),(g,h) = boxes[j]
            if a+e<=0<=b+f and c+g<=0<=d+h:
                count += 1
                if len(sample)<4:
                    sample.append((ids[i],ids[j]))
    print("overlapping unordered prefix pairs =",count,"sample =",sample,flush=True)
    return count == 0

for A,b in ((1,-1),(1,0),(2,0)):
    t0 = rootbox(A,b)
    for a,t in ((A,t0),(-A,tuple(neg(I) for I in t0))):
        print("\n(a,b), inside root rectangle / 2^64 =", (a,b),t,flush=True)
        for K in (8,12,16,20,24,30):
            if test(t,K):
                break
```
