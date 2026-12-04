```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import math
from functools import lru_cache
import numpy as np
from scipy.linalg import eigvalsh
import sympy as sp

# Determine whether the n=21 near miss was uniquely closest. The other
# two strata already have certified ratios >4.93, so only d=1 needs rescanning.
B = 432
D = 1 << B
D2 = D*D
target = (21,12,1,3)
orders = range(21,200)

def gap(I):
    return I[0][0]-I[1][1], I[0][1]-I[1][0]

def sturm(h,den,c):
    dd = den*den
    prev,cur,scale,last,changes = 0,1,1,1,0
    for v in c:
        t = h if v else 1
        z = h*h-v*dd if v else h
        prev,cur = cur,z*cur-dd*t*scale*prev
        scale = t
        if cur:
            sign = 1 if cur>0 else -1
            changes += sign != last
            last = sign
    return changes if cur else -1

def generic(a,b,S):
    L = S+(2 if a else 0)
    c = [0]*(L+1)
    if a:
        c[0] = c[-1] = a
        c[1] = c[-2] = b
    else:
        c[0] = c[-1] = b
    n,m = L+1+sum(c), L+1+sum(v>0 for v in c)
    if not a and b<=1:
        xs = [2*math.cos(j*math.pi/(n+1)) for j in (1,2)]
    elif not a and b==2:
        xs = [2.,2*math.cos(math.pi/(n-3))]
    else:
        A = np.zeros((m,m))
        for j in range(L):
            A[j,j+1] = A[j+1,j] = 1
        k = L+1
        for j,v in enumerate(c):
            if v:
                A[k,j] = A[j,k] = math.sqrt(v)
                k += 1
        xs = eigvalsh(A,subset_by_index=[m-2,m-1])[::-1]
    den = 1<<38
    I = []
    for rank,x in enumerate(xs,1):
        m,r = round(x*den),2
        while sturm(m-r,den,c)!=rank or sturm(m+r,den,c)!=rank-1:
            r *= 2
            assert r<den//100
        I.append(((m-r)*(D//den),(m+r)*(D//den)))
    return I

def terms(i,a,b):
    u,p = i*i,D2+i*i
    if a:
        e = p*p-a*u*D2
        if e<=0:
            return None
        f = ((p-b*u)*e-p*p*u)*D2
        return f,(D2-u)*p*e-f
    f = (p-b*u)*D2
    return f,(D2-u)*p-f

@lru_cache(None)
def center(a,b):
    if not a:
        i = math.isqrt(D2//(b-1))
    else:
        l,r = 0,D
        while r-l>1:
            m = (l+r)//2
            z = terms(m,a,b)
            if z is not None and z[0]>0:
                l = m
            else:
                r = m
        i = l
    q = i/D
    u,p = q*q,1+q*q
    if a:
        e = p*p-a*u
        der = (1-b)*e+(p-b*u)*(2*p-a)-2*p*u-p*p
    else:
        e,der = 1,1-b
    return i,q,(1-u)*p*e/(-2*q*der)

def powlo(i,k):
    v = D
    while k:
        if k&1:
            v = v*i >> B
        k >>= 1
        if k:
            i = i*i >> B
    return v

def isolate(a,b,S):
    if (not a and (2-b)*S+4>=0) or (
        0<a<4 and ((2-b)*(4-a)-4)*S+4*(4-a)>=0):
        return generic(a,b,S)
    i,q,coef = center(a,b)
    step = max(1,round(D*coef*q**S))
    def above(k,s):
        z = terms(k,a,b)
        if z is None:
            return False
        f,h = z
        m = s*h
        diff = (f<<B)-m*powlo(k,S)
        if abs(diff)>abs(m)*S:
            return diff>0
        return (f<<(B*S))>m*k**S
    I = []
    for s in (1,-1):
        g = max(1,min(D-1,i-s*step))
        w = max(4,step//4096)
        lo,hi = max(0,g-w),min(D,g+w)
        r = w
        while lo and not above(lo,s):
            r *= 4
            lo = max(0,g-r)
        r = w
        while hi<D and above(hi,s):
            r *= 4
            hi = min(D,g+r)
        while not lo or hi==D or terms(hi,a,b) is None or hi-lo>max(8,abs((lo+hi)//2-i)//1024):
            m = (lo+hi)//2
            assert lo<m<hi
            if above(m,s):
                lo = m
            else:
                hi = m
        I.append((hi+D2//hi,lo+(D2+lo-1)//lo))
    assert I[0][0]>I[1][1]
    return I

other = None
seen = 0
for n in orders:
    gs = [gap(isolate(0,j,n-2*j-1)) for j in range((n-2)//2+1)]
    bu = min(u for l,u in gs)
    for t in range(2,(n-4)//2+1):
        L = n-1-2*t
        for a in range(1,t):
            b = t-a
            pars = (n,L,a,b)
            if pars==target:
                continue
            gl,gu = gap(isolate(a,b,L-2))
            seen += 1
            if other is None or gl*other[1]<bu*other[0]:
                other = gl,bu,pars
print("other d=1 tuples:",seen,"uniform ratio lower bound / 10^9:",
      other[0]*10**9//other[1],"lower-bound witness:",other[2],flush=True)

# Independent small certificate: expand the specified path-deletion
# formula over Z[x], isolate all real roots with multiplicities, and
# verify the top two intervals by exact Sturm inertia at both endpoints.
x = sp.symbols("x")
X = sp.Poly(x,x)
P = [sp.Poly(1,x),X]
for k in range(2,22):
    P.append(X*P[-1]-P[-2])
Q = 10**15
def direct(L,marks):
    marks = [(v,c) for v,c in marks if c]
    W = sum(c for v,c in marks)
    F = sp.Poly(0,x)
    for mask in range(1<<len(marks)):
        U = [e for i,e in enumerate(marks) if mask>>i&1]
        z = X**(W-len(U))*math.prod(-c for v,c in U)
        prior = -1
        for v in [v for v,c in U]+[L+1]:
            z *= P[v-prior-1]
            prior = v
        F += z
    rs = F.intervals(eps=sp.Rational(1,10**20))
    assert sum(m for _,m in rs)==L+1+W
    c = [0]*(L+1)
    for v,k in marks:
        c[v] = k
    I = []
    for (lo,hi),mult in reversed(rs):
        for _ in range(mult):
            rank = len(I)+1
            l,u = int(sp.floor(Q*lo))-1,int(sp.ceiling(Q*hi))+1
            assert sturm(l,Q,c)==rank and sturm(u,Q,c)==rank-1
            I.append((l,u))
            if len(I)==2:
                return F,I
F,I = direct(12,[(0,1),(1,3),(11,3),(12,1)])
Cs = [direct(20-2*j,[(0,j),(20-2*j,j)]) for j in range(10)]
gs = [gap(C) for _,C in Cs]
j = min(range(10),key=lambda k:gs[k][1])
assert all(gs[k][0]>gs[j][1] for k in range(10) if k!=j)
gl,gu = gap(I)
bl,bu = gs[j]
print("n=21 split characteristic polynomial:",sp.factor(F.as_expr()))
print("best comet j:",j,"characteristic polynomial:",sp.factor(Cs[j][0].as_expr()))
print("top-two eigenvalue intervals / 10^15: split",I,"best comet",Cs[j][1])
print("all ten comet gap intervals / 10^15, increasing j:",gs)
print("closest ratio bracket / 10^12:",gl*10**12//bu,(gu*10**12+bl-1)//bl)
print("strictly closer than every other d=1 tuple:",gu*other[1]<bl*other[0])
```
