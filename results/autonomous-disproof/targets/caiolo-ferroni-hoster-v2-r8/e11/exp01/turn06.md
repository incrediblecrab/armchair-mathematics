```python
from fractions import Fraction
from functools import cache
from math import comb, factorial, sqrt
import numpy as np

# Cover u=1/q in [0,1/2] by certified dyadic intervals, not sampled q's.
# At each interval test every vertex of 1 >= p1 >= ... >= p[d-1] >= 0.
# With t=-z/q, the nonempty prefix vertices (scaled by u) are
# u*K_d(-t,u) - t*sum_{i<=l} [d i]_u K_i(-t,u) K_(d-i)(-t,u).
# The empty vertex is K_d itself. Positive rescalings do not change signs.

bits=640
B=1<<bits
w=bits//8
bias=B//2

@cache
def gb(n,k,u):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,u)+u**k*gb(n-1,k,u)

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j]+=x*y
    return v

@cache
def K(n,u):
    if n<=2: return (1,)
    d=n-1
    v=list(K(d,u))
    v += [0]*(1+d//2-len(v))
    for i in range(1,d):
        h=u**(i-1)
        for j,x in enumerate(term(d,i,u)): v[j+1]+=h*x
    return tuple(v)

@cache
def term(d,i,u):
    if i>d-i: return term(d,d-i,u)
    h=gb(d,i,u)
    return tuple(h*x for x in mul(K(i,u),K(d-i,u)))

@cache
def proposals(d,m,h):
    # Floating roots ONLY propose cuts. No floating assertion is a certificate.
    u=(m+0.5)/(1<<h)
    k=d//2
    a=K(d,u)
    v=np.zeros(k+1)
    v[:len(a)]=a
    def roots(c):
        r=np.roots(np.trim_zeros(c,'b')[::-1])
        assert all(abs(s.imag)<1e-6*max(1,abs(s.real)) and s.real<0 for s in r)
        return sorted(-s.real for s in r)+[float('inf')]
    rr=[roots(v)]
    v*=u
    for i in range(1,d):
        b=term(d,i,u)
        v[1:1+len(b)]+=b
        rr.append(roots(v))
    out=[]
    for j in range(1,k):
        lo=max(r[j-1] for r in rr)
        hi=min(r[j] for r in rr)
        assert lo<hi,(d,m,h,j,lo,hi)
        t=Fraction(sqrt(lo*hi)).limit_denominator(4096)
        if not lo<float(t)<hi:
            t=Fraction(sqrt(lo*hi)).limit_denominator(1<<20)
        out.append(t)
    return tuple(out)

def hom(a,t,k):
    n,D=t.numerator,t.denominator
    x=a[-1]
    pw=D
    for v in reversed(a[:-1]):
        x=v*pw-n*x
        pw*=D
    return x*D**(k+1-len(a))

@cache
def offset(L):
    return bias*((1<<(L*bits))-1)//(B-1)

def lower(x,m,h):
    # Balanced base-B digits are exact coefficients of a polynomial in u.
    # Interval Horner: round DOWN to 192 fractional bits after each multiply.
    # Thus a strictly positive result proves positivity on the entire cell.
    L=abs(x).bit_length()//bits+2
    s=(x+offset(L)).to_bytes(L*w,'little')
    a=0
    for j in range((L-1)*w,-1,-w):
        c=int.from_bytes(s[j:j+w],'little')-bias
        a=((a*(m if a>=0 else m+1))>>h)+(c<<192)
    return a

@cache
def packed(d,t):
    k=d//2
    assert (d+1)*factorial(d)*max(t.numerator,t.denominator)**k<B//4
    a=hom(K(d,B),t,k)
    v=B*a
    out=[a]
    for i in range(1,d):
        v-=t.numerator*hom(term(d,i,B),t,k-1)
        out.append(v)
    return tuple(out)

def cover(d):
    k=d//2
    leaves=tests=maxh=0
    example=None
    def rec(m,h,old):
        nonlocal leaves,tests,maxh,example
        assert h<30,(d,m,h)
        cs=list(old)
        for j,t in enumerate(cs,1):
            if t is not None: continue
            t=proposals(d,m,h)[j-1]
            tests+=1
            if all(lower((-1)**j*x,m,h)>0 for x in packed(d,t)):
                cs[j-1]=t
        if None not in cs:
            assert all(a<b for a,b in zip(cs,cs[1:])),(d,m,h,cs)
            leaves+=1
            maxh=max(h,maxh)
            if (m+1)*2==1<<h: example=(m,h,tuple(map(str,cs)))
            return
        rec(2*m,h+1,cs)
        rec(2*m+1,h+1,cs)
    rec(0,1,[None]*(k-1))
    print("d",d,"CERTIFIED all q>=2; leaves,max_depth,cut_tests:",
          leaves,maxh,tests,flush=True)
    if d in (6,10,16): print("cell adjoining q=2 (m,h,cuts/q):",example,flush=True)
    for f in (packed,proposals,term,K,gb): f.cache_clear()

for d in range(4,23): cover(d)
```
