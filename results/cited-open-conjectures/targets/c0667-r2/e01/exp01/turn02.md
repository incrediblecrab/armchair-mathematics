```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import math, time
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.linalg import eigvalsh

start = time.monotonic()
B = 432
D = 1 << B
TOL = 1 << 27
orders = range(21, 200)

def powlo(i, k):
    v = D
    while k:
        if k & 1:
            v = v*i >> B
        k >>= 1
        if k:
            i = i*i >> B
    return v

def data(i, a, b, d):
    u = i*i >> B
    uu = u*u >> B
    if not d:
        f = D + (1-b)*u
        return D, f, D-uu-f
    e = D + (1-a)*u
    j = u*((a-1)*D-u) >> B
    jv = j*powlo(i, 2*d) >> B
    V = e+jv
    f = ((D-uu-b*u)*e-b*u*jv) >> B
    return V, f, ((D-uu)*V >> B)-f

# Eliminate all leaves and the unmarked path interiors. In each
# reflection sector "above its largest root" is a Sturm positivity test.
# With q+1/q=x>2, u=q^2, the outer arm determinant has sign V;
# the remaining hub pivot has sign (F-s*q^S*H)/V when V>0.
def above(i, a, b, d, S, s):
    v, f, h = data(i,a,b,d)
    z = f - (s*h*powlo(i,S) >> B)
    if min(v,z) > TOL:
        return True
    if min(v,z) < -TOL:
        return False
    # Exact fallback. For the fast test, powers have error <= exponent/D.
    # Since a,b,d,S<200 and a,b<=98, in units of 1/D the errors in
    # J*q^(2d), F, H, and Z are <21000, 2200000, 2300000, 10000000.
    q = Fraction(i,D)
    u = q*q
    if d:
        e, j = 1+(1-a)*u, u*(a-1-u)
        jv = j*u**d
        v = e+jv
        f = (1-u*u-b*u)*e-b*u*jv
    else:
        v, f = 1, 1+(1-b)*u
    h = (1-u*u)*v-f
    return v > 0 and f-s*h*q**S > 0

@lru_cache(None)
def center(a,b,d):
    if not d:
        i = math.isqrt(D*D//(b-1))
        q = i/D
        return i, q, (D-(i*i >> B)**2//D)/((b-1)*2*q)
    l,r = 0.,1.
    for _ in range(56):
        q = (l+r)*0.5
        u = q*q
        e,j = 1+(1-a)*u, u*(a-1-u)
        jv = j*u**d
        if e+jv > 0 and (1-u*u-b*u)*e > b*u*jv:
            l = q
        else:
            r = q
    q = (l+r)*0.5
    u = q*q
    e,j,k = 1+(1-a)*u, u*(a-1-u), 1-u*u-b*u
    der = 2*q*((-2*u-b)*e+(1-a)*k-b*u**d*((d+1)*j+u*(a-1-2*u)))
    assert der < 0
    i = round(q*D)
    for _ in range(11):
        v,f,h = data(i,a,b,d)
        delta = round(f/der)
        if abs(delta) < 16:
            break
        i -= delta
    v,f,h = data(i,a,b,d)
    return i, i/D, max(1., (h+f)/-der)

def sturm(i, den, leaves):
    prev,cur,lastscale,lastsign,changes = 0,1,1,1,0
    dd = den*den
    for c in leaves:
        scale = i if c else 1
        diag = i*i-c*dd if c else i
        prev,cur = cur,diag*cur-dd*scale*lastscale*prev
        lastscale = scale
        if cur:
            sign = 1 if cur>0 else -1
            changes += sign != lastsign
            lastsign = sign
    return changes if cur else -1

def generic(a,b,d,S):
    L = 2*d+S
    leaves = [0]*(L+1)
    leaves[d] = leaves[L-d] = b
    if d:
        leaves[0] = leaves[L] = a
    m = L+1+sum(c>0 for c in leaves)
    n = L+1+sum(leaves)
    if not d and b<=1:
        xs = [2*math.cos(j*math.pi/(n+1)) for j in (1,2)]
    elif not d and b==2:
        xs = [2,2*math.cos(math.pi/(n-3))]
    else:
        A = np.zeros((m,m))
        for k in range(L):
            A[k,k+1] = A[k+1,k] = 1
        k = L+1
        for j,c in enumerate(leaves):
            if c:
                A[k,j] = A[j,k] = math.sqrt(c)
                k += 1
        xs = eigvalsh(A,subset_by_index=[m-2,m-1])[::-1]
    den = 1 << 38
    out = []
    for rank,x in enumerate(xs,1):
        m = round(x*den)
        r = 2
        while not (sturm(m-r,den,leaves)==rank and sturm(m+r,den,leaves)==rank-1):
            r *= 2
            assert r < den//100
        out.append(((m-r)*(D//den),(m+r)*(D//den)))
    return tuple(out)

def isolate(a,b,d,S):
    # Avoid q coordinates if the odd root is at or below 2. At x=2
    # twice the outward prefix determinant of length d is 2+d*(2-a).
    if d:
        v = 2+d*(2-a)
        if v>0 and ((2-b)*S+4)*v >= 2*S*(v-2+a):
            return generic(a,b,d,S)
    elif (2-b)*S+4 >= 0:
        return generic(a,b,d,S)
    i,q,coef = center(a,b,d)
    step = max(1, round(coef*q**S))
    out = []
    for s in (1,-1):
        g = max(1,min(D-1,i-s*step))
        w = max(4,step//4096)
        lo,hi = max(0,g-w),min(D,g+w)
        r = w
        while lo and not above(lo,a,b,d,S,s):
            r *= 4
            lo = max(0,g-r)
        r = w
        while hi<D and above(hi,a,b,d,S,s):
            r *= 4
            hi = min(D,g+r)
        while not lo or hi==D or hi-lo > max(8,abs((lo+hi)//2-i)//512):
            m = (lo+hi)//2
            assert lo < m < hi, (a,b,d,S,s)
            if above(m,a,b,d,S,s):
                lo = m
            else:
                hi = m
        out.append((hi+D*D//hi,lo+(D*D+lo-1)//lo))
    # The odd and even half matrices interlace: a rank-one change at
    # an edge center, a one-row principal extension at a vertex center.
    assert out[0][0] > out[1][1], (a,b,d,S,out)
    return tuple(out)

def gap(I):
    return I[0][0]-I[1][1], I[0][1]-I[1][0]

comets,best = {},{}
for n in orders:
    gs = []
    for j in range((n-2)//2+1):
        I = isolate(0,j,0,n-2*j-1)
        comets[n,j] = I
        gs.append(gap(I))
    best[n] = min(l for l,u in gs), min(u for l,u in gs)
print("comets", len(comets), flush=True)

def sweep(boundary, cutoff):
    count = overlaps = 0
    low = high = None
    last = None
    for n in orders:
        if time.monotonic()-start > cutoff:
            break
        for t in range(2,(n-6)//2+1):
            L = n-1-2*t
            aa = ((1,) if t==2 else (1,t-1)) if boundary else range(2,t-1)
            for a in aa:
                b = t-a
                for d in range(2,(L-1)//2+1):
                    I = isolate(a,b,d,L-2*d)
                    gl,gu = gap(I)
                    bl,bu = best[n]
                    count += 1
                    if low is None or gl*low[1] < bu*low[0]:
                        low = gl,bu
                    if high is None or gu*high[1] < bl*high[0]:
                        high = gu,bl,n,L,a,b,d
                    if gu < bl:
                        print("WIN n,L,a,b,d", (n,L,a,b,d), "dyadic denominator 2^432", I)
                        for j in range((n-2)//2+1):
                            print(j,comets[n,j])
                        raise SystemExit
                    if gl <= bu:
                        if overlaps < 5:
                            print("OVERLAP",n,L,a,b,d,flush=True)
                        overlaps += 1
        last = n
        if n%25 == 0:
            print("progress",boundary,n,count,round(time.monotonic()-start,1),flush=True)
    if count:
        print("boundary" if boundary else "interior",
              "complete orders 21 through",last,"tuples",count,"overlaps",overlaps,
              "min ratio times 10^6 bracket",low[0]*10**6//low[1],
              (high[0]*10**6+high[1]-1)//high[1],
              "upper witness n,L,a,b,d",high[2:],flush=True)

sweep(True,275)
sweep(False,275)
print("elapsed", round(time.monotonic()-start,1))
```
