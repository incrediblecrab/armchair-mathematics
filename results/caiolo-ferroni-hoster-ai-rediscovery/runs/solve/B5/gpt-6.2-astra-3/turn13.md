```python
# Search duals of paving matroids. In a rank-r copaving matroid on n
# elements, the circuits C of size <=r are complements of the large
# hyperplanes of the rank-(n-r) paving dual. Thus |C union D|>=r+2.
# Proper flat chains see at most one circuit defect. Consequently their
# flag-vector corrections from U_{r,n} add, including for different sizes.
# Try to certify every permissible mix, not just individual examples.
import math, time
from functools import lru_cache as memo
from fractions import Fraction
from collections import Counter
import sympy as sp

def C(n,k):
    return math.comb(n,k) if 0<=k<=n else 0
@memo(None)
def E(n):
    if n<2:return (1,)
    p=E(n-1)
    return tuple((i+1)*(p[i] if i<len(p) else 0)+(n-i)*(p[i-1] if i else 0) for i in range(n))
def add(h,f,m,d):
    for i,t in enumerate(f):
        for j in range(1,d): h[i+j]+=m*t
@memo(None)
def U(r,n):
    if r==0:return (1,)
    h=[C(n-1,r-1)]+[0]*(r-1)
    for i in range(r-1):
        add(h,E(i),C(n,i)*C(n-i-1,r-i-1),r-i)
    assert h==h[::-1]
    return tuple(h)
@memo(None)
def one(r,n,b):
    # Unique exceptional circuit of size b: truncate
    # U_{b-1,b} + Boolean_{n-b} to rank r.
    if b==1:return U(r,n-1)
    if b>r:return U(r,n)
    s=b-1;o=n-b
    h=[0]*r
    for i in range(s):
        for j in range(min(o,r-i-1)+1):
            d=r-i-j
            w=sum(C(b-i-1,t)*C(o-j,d-1-t) for t in range(s-i))
            if i+j==0:h[0]=w
            if d>1:add(h,E(i+j),C(b,i)*C(o,j)*w,d)
    for j in range(r-s-1):
        add(h,one(s+j,b+j,b) if j else U(s,b),
            C(o,j)*C(o-j-1,r-s-j-1),r-s-j)
    assert h==h[::-1],(r,n,b,h)
    return tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(c*C(d-2*i,j-i) for i,c in enumerate(g)))
    return tuple(g)
def ev(g,a,b):
    # b^degree*g(a/b).
    val=g[-1];scale=b
    for t in g[-2::-1]:
        val=val*a+t*scale;scale*=b
    return val
def test(r,n):
    g=gamma(U(r,n));deg=len(g)-1
    bs=range(1,r+1)
    gs=[gamma(one(r,n,b)) for b in bs]
    # Cost 1 counts (r+1)-sets containing C. Cost 2 counts (r-1)-sets
    # missing <=1 point of C. Either cost sums to <= its budget.
    W=C(n,r+1);V=C(n,r-1)
    w=[C(n-b,r+1-b) for b in bs]
    v=[C(n-b,r-1-b)+b*C(n-b,r-b) for b in bs]
    # To certify sign eps at t, it suffices to find lambda in [0,1]
    # such that for each b, eps*(g_b-g)+eps*g*cost_lambda(b)>0.
    # Solve this one-dimensional LP with integer cross multiplication.
    def sign(a,b,eps):
        y=eps*ev(g,a,b)
        if y<=0:return False
        lo=(0,1);hi=(1,1)
        for f,wi,vi in zip(gs,w,v):
            z=(eps*ev(f,a,b)-y)*V*W+y*vi*W
            slope=y*(wi*V-vi*W)
            if slope==0:
                if z<=0:return False
            elif slope>0:
                if -z*lo[1]>=lo[0]*slope:lo=(-z,slope)
            else:
                if z*hi[1]<=hi[0]*(-slope):hi=(z,-slope)
            if lo[0]*hi[1]>=hi[0]*lo[1]:return False
        return True
    # All actual gamma coefficients nonnegative, so start at 0. A
    # common rational probe of each successive sign isolates deg
    # distinct negative roots for every actual matroid in this class.
    want=-1; probes=[]
    for t in grid:
        if sign(-t.numerator,t.denominator,want):
            probes.append(str(-t));want=-want
            if len(probes)==deg:return probes
    return None

grid=sorted(set(Fraction(max(1,round(10**(i/55)*10**6)),10**6) for i in range(-260,185)))
start=time.monotonic(); failures=[]; certified=[]; example=None
for n in range(7,51):
    for r in range(5,min(n-2,21)+1):
        cert=test(r,n)
        if cert:
            certified.append((r,n))
            if (r,n)==(13,25): example=cert
        else:failures.append((r,n))
    if time.monotonic()-start>130:break
print("complete ground sizes through",n,"(ranks 5..min(n-2,21))")
print("pairs certified for ALL copaving matroids:",len(certified))
print("unresolved by common probes:",len(failures),failures[:25])
print("rank 13 on 25 elements, rational gamma probes:",example)
```
