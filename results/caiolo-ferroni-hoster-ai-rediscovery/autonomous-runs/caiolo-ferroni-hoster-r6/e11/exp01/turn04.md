```python
from math import comb, lcm
from functools import cache
from fractions import Fraction as Q
import numpy as np

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def add(p,f,l,m):
    for i,x in enumerate(f):
        for j in range(i,i+l):
            p[j] += m*x

@cache
def B(i):
    if i==0: return (1,)
    p=[0]*(i+1)
    for j in range(i):
        e=i-j
        add(p,B(j),e+1,(-1)**(e+1)*C(i,j))
    return tuple(p)

@cache
def A(c,j):
    if c==1: return B(j)
    h=c-1+j
    p=[0]*(h+1)
    for a in range(c-1):
        for b in range(j+1):
            e=h-a-b
            add(p,B(a+b),e+1,(-1)**(e+1)*C(c,a)*C(j,b))
    for b in range(j):
        e=j-b
        add(p,A(c,b),e+1,(-1)**(e+1)*C(j,b))
    return tuple(p)

def gamma(p):
    p=list(p); d=len(p)-1; out=[]
    for j in range(d//2+1):
        v=p[j]; out.append(v)
        for i in range(d-2*j+1): p[j+i]-=v*C(d-2*j,i)
    assert not any(p)
    return tuple(out)

@cache
def terms(r,c):
    out=[]
    if not c:
        for i in range(r):
            p=[0]*r; e=r-i
            add(p,B(i),e,(-1)**(e+1))
            out.append(gamma(p))
    else:
        for j in range(r-c+1):
            i=j+c-1; e=r-i; p=[0]*r
            add(p,A(c,j),e,(-1)**(e+1))
            add(p,B(i),e,-c*(-1)**(e+1))
            if e>1: add(p,B(i+1),e-1,-(-1)**e)
            out.append(gamma(p))
    return tuple(out)

@cache
def vec(r,n,c):
    return tuple(sum(C(n-c,j)*v for j,v in enumerate(col))
                 for col in zip(*terms(r,c)))

assert vec(5,8,2)==(-20,-303,-168)

@cache
def pack(n,h,I):
    if h>n: return 0
    if I<0 or 2*h-n>I: return 1
    assert I<h
    bd=[C(n,I+1)//C(h,I+1)]
    if h: bd.append(n*pack(n-1,h-1,I-1)//h)
    if n>h: bd.append(n*pack(n-1,h,I)//(n-h))
    if h*h>n*I: bd.append(n*(h-I)//(h*h-n*I))
    return min(bd)

@cache
def model(r,n,a):
    k=n-r
    ds=tuple(range(max(a,r+2-a),r+1))
    ub=[]
    for d in ds:
        I=2*d-r-2; J=k-2
        u=min(pack(n,d,I),pack(n,n-d,J))-int(d==a)
        # Each remaining circuit contains at least r+2-a elements
        # outside A. Trim to this size whenever trimming is injective.
        q=r+2-a
        if q>I: u=min(u,pack(n-a,q,I))
        # Likewise trim its complementary hyperplane inside A.
        q=r+2-d
        if q>J: u=min(u,pack(a,q,J))
        assert u>=0
        ub.append(u)
    # Each (r+1)-set contains at most one exceptional circuit.
    wt=tuple(C(n-d,r+1-d) for d in ds)
    cap=C(n,r+1)-C(n-a,r+1-a)
    return ds,tuple(ub),wt,cap

def ev(p,z):
    a=-z.numerator; b=z.denominator; v=0
    for j,x in enumerate(reversed(p)): v=v*a+x*b**j
    return v

def fixed(r,n,z,j):
    s=(-1)**j
    vs=[s*ev(vec(r,n,c),z) for c in range(r+1)]
    if vs[0]<=0: return False
    for a in range(1,r+1):
        ds,ub,w,cap=model(r,n,a)
        base=vs[0]+vs[a]
        if base<=0: return False
        loss=[max(0,-vs[d]) for d in ds]
        if sum(u*v for u,v in zip(ub,loss))<base: continue
        # One-resource fractional knapsack gives an exact upper bound;
        # actual loss is integral, so rounding the last profit down is valid.
        used=0
        for i in sorted(range(len(ds)),key=lambda i: Q(loss[i],w[i]),reverse=True):
            take=min(cap,ub[i]*w[i])
            used+=take*loss[i]//w[i]
            cap-=take
            if not cap: break
        if used>=base: return False
    return True

def newton(r,N):
    rows=[]
    for c in range(r+1):
        s=max(0,2*c-r-1)
        ds=[tuple(C(n,s)*v for v in vec(r,n,c)) for n in range(N,N+r+1)]
        den=C(c,s); dif=[]
        while len(ds)>1:
            dif.append(ds[0])
            ds=[tuple(y-x for x,y in zip(a,b)) for a,b in zip(ds,ds[1:])]
        assert not any(ds[0])
        rows.append((dif,den))
    L=lcm(*(den for _,den in rows))
    return [[tuple(v*(L//den) for v in dif[i]) for dif,den in rows] for i in range(r)]

def tail(rows,z,j):
    for i,row in enumerate(rows):
        v=[(-1)**j*ev(p,z) for p in row]
        low=v[0]+sum(min(t,0) for t in v[1:])
        if low<0 or (i==0 and low==0): return False
    return True

def roots(p):
    zz=np.roots(np.array(p[::-1],dtype=float))
    assert np.max(abs(zz.imag))<1e-5 and max(zz.real)<0
    return sorted(-x.real for x in zz)

def proposals(lo,hi):
    if lo>=hi: return
    seen=set()
    for w in [.5,.65,.35,.8,.2,.9,.1,.95,.05,.97,.03,.99,.01]:
        t=lo**(1-w)*hi**w
        for d in [max(5,int(3/t)),max(120,int(100/t))]:
            z=Q(float(t)).limit_denominator(d)
            if lo<float(z)<hi and z not in seen:
                seen.add(z)
                yield z

for r in range(5,21):
    N=3*r
    tr=newton(r,N)
    ns=list(range(r+2,N))
    rr={n:roots(vec(r,n,0)) for n in ns+[N]}
    inf=roots(tr[-1][0])
    allroots=list(rr.values())+[inf]
    global_nodes=[]; fixed_misses=[]; tail_misses=[]
    for j in range(1,len(inf)):
        lo=max(p[j-1] for p in allroots); hi=min(p[j] for p in allroots)
        z=next((z for z in proposals(lo,hi) if tail(tr,z,j)
                and all(fixed(r,n,z,j) for n in ns)),None)
        global_nodes.append(str(z) if z is not None else "-")
        if z is not None: continue
        for n in ns:
            if not any(fixed(r,n,z,j) for z in proposals(rr[n][j-1],rr[n][j])):
                fixed_misses.append((n-r,j))
        if not any(tail(tr,z,j) for z in proposals(max(rr[N][j-1],inf[j-1]),
                                                    min(rr[N][j],inf[j]))):
            tail_misses.append(j)
    print("r",r,"nodes common to ALL k>=2",global_nodes,
          "fixed (k,gap) misses",fixed_misses,"tail misses",tail_misses,flush=True)
```
