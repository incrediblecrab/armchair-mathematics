```python
from fractions import Fraction as F
from functools import cache
from math import factorial, sqrt
import numpy as np

# Cover every integer q >= 2. Use point certificates for 2..63 and
# interval certificates on the whole real tail u=1/q in [0,1/64].
# This avoids subdividing neighborhoods of small non-field orders.
bits = 768
B = 1 << bits
width = bits // 8

@cache
def gb(n,i,u):
    if i == 0 or i == n: return 1
    return gb(n-1,i-1,u) + u**i * gb(n-1,i,u)

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j] += x*y
    return v

@cache
def term(d,i,u):
    if 2*i > d: return term(d,d-i,u)
    h = gb(d,i,u)
    return tuple(h*x for x in mul(K(i,u),K(d-i,u)))

@cache
def K(n,u):
    if n <= 2: return (1,)
    d = n-1
    v = list(K(d,u))
    v += [0]*(d//2+1-len(v))
    for i in range(1,d):
        h = u**(i-1)
        for j,x in enumerate(term(d,i,u)): v[j+1] += h*x
    return tuple(v)

def hom(a,t,k):
    n,D = t.numerator,t.denominator
    x = a[-1]
    pw = D
    for v in reversed(a[:-1]):
        x = v*pw-n*x
        pw *= D
    return x*D**(k+1-len(a))

def propose(d,u):
    k = d//2
    v = np.zeros(k+1)
    a = K(d,u)
    v[:len(a)] = a
    def roots(c):
        r = np.roots(np.trim_zeros(c,'b')[::-1])
        return sorted(-x.real for x in r)+[float('inf')]
    rr = [roots(v)]
    v *= u
    for i in range(1,d):
        b = term(d,i,u)
        v[1:1+len(b)] += b
        rr.append(roots(v))
    out = []
    for j in range(1,k):
        lo,hi = max(r[j-1] for r in rr),min(r[j] for r in rr)
        assert 0 < lo < hi, ("proposal only",d,u,j,lo,hi)
        t = F(sqrt(lo*hi)).limit_denominator(4096)
        if not lo < float(t) < hi: t = F(sqrt(lo*hi)).limit_denominator(1<<20)
        out.append(t)
    return out

@cache
def packed(d,t):
    k = d//2
    assert (d+1)*factorial(d)*max(t.numerator,t.denominator)**k < B//4
    a = hom(K(d,B),t,k)
    v = B*a
    out = [a]
    for i in range(1,d):
        v -= t.numerator*hom(term(d,i,B),t,k-1)
        out.append(v)
    return tuple(out)

@cache
def offset(L):
    return (B//2)*((1<<(L*bits))-1)//(B-1)

def lower(x,m,h):
    L = abs(x).bit_length()//bits+2
    raw = (x+offset(L)).to_bytes(L*width,'little')
    a = 0
    for j in range((L-1)*width,-1,-width):
        c = int.from_bytes(raw[j:j+width],'little')-B//2
        a = ((a*(m if a>=0 else m+1)) >> h) + (c<<192)
    return a

@cache
def P(n,q):
    # G_n(q*z,q), independently scaled for point tests.
    if n <= 1: return (1,)
    d = n-1
    v = [q**d*x for x in P(d,q)]
    v += [0]*(d//2+1-len(v))
    for i in range(1,d//2+1):
        h = q*gb(d,i,q)*(q**(d-i)+(q**i if 2*i!=d else 0))
        for j,x in enumerate(mul(P(i,q),P(d-i,q))): v[j+1] += h*x
    return tuple(v)

def finite(d):
    k = d//2
    checked = 0
    for q in range(2,64):
        cs = propose(d,1/q)
        assert all(t<s for t,s in zip(cs,cs[1:]))
        for j,t in enumerate(cs,1):
            s = (-1)**j
            v = hom(P(d,q),t,k)
            assert s*v > 0, (d,q,j,"empty")
            vals = [hom(P(i,q),t,len(P(i,q))-1) for i in range(d)]
            for i in range(1,d):
                gap = k-1-(len(P(i,q))-1)-(len(P(d-i,q))-1)
                v -= q*t.numerator*gb(d,i,q)*vals[i]*vals[d-i]*t.denominator**gap
                assert s*v > 0, (d,q,j,i)
                checked += 1
    return checked

def tail(d):
    k = d//2
    leaves = tests = maxh = 0
    def rec(m,h,old):
        nonlocal leaves,tests,maxh
        assert h < 28
        cs = old[:]
        new = propose(d,(m+0.5)/(1<<h))
        for j,t in enumerate(new,1):
            if cs[j-1] is not None: continue
            tests += 1
            if all(lower((-1)**j*x,m,h)>0 for x in packed(d,t)):
                cs[j-1] = t
        if None not in cs:
            assert all(t<s for t,s in zip(cs,cs[1:]))
            leaves += 1
            maxh = max(maxh,h)
        else:
            rec(2*m,h+1,cs)
            rec(2*m+1,h+1,cs)
    rec(0,6,[None]*(k-1))
    return leaves,maxh,tests

for d in range(23,37):
    f = finite(d)
    l,h,t = tail(d)
    print("CERTIFIED d",d,"q=2..63 nonempty prefix signs",f,
          "all real q>=64: leaves, depth, cut tests",l,h,t,flush=True)
    for fn in (packed,term,K,gb,P): fn.cache_clear()
```
