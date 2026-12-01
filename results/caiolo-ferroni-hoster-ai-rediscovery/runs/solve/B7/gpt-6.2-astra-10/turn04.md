```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols
x=symbols('x')
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Types of flats; each row gives rank and strict lower-flat counts.
def base(kind,r,v):
    A=[]
    for i in range(r+1):
        if kind=='U': row=[comb(v if i==r else i,j) for j in range(i)]
        if kind=='P': row=[ga(i,j,v) for j in range(i)]
        if kind=='A': row=([1]+[v**(i-j)*ga(i-1,j-1,v) for j in range(1,i)]) if i else []
        A.append((i,dict(enumerate(row))))
    return A

def prod(A,B):
    C=[]
    n=len(B)
    for i,(r,D) in enumerate(A):
        for j,(s,E) in enumerate(B):
            C.append((r+s,{u*n+v:a*b for u,a in (D|{i:1}).items()
                            for v,b in (E|{j:1}).items() if (u,v)!=(i,j)}))
    return C

def trunc(A,r):
    if r>=A[-1][0]:return A
    inds=[i for i,(s,_) in enumerate(A) if s<r]+[len(A)-1]
    ids={i:j for j,i in enumerate(inds)}
    return [(min(A[i][0],r),{ids[k]:v for k,v in A[i][1].items() if k in ids}) for i in inds]

# Propositions 4.6 and 4.7, using only polynomials of lower intervals.
def calc(A):
    fs=[]
    for i,(r,D) in enumerate(A):
        if not r: fs.append([1]);continue
        f=[0]*(r+1); h=[0]*(r+1)
        for k,m in D.items():
            d=r-A[k][0]; m*=(-1)**d
            for j,c in enumerate(fs[k]):
                z=m*c
                f[j]-=z
                if j+d+1<=r:f[j+d+1]+=z
                if i==len(A)-1:h[j+d]+=z
        for j in range(1,r+1):f[j]+=f[j-1]
        fs.append(f)
    h=[a+b for a,b in zip(f,h)]
    assert h.pop()==0
    d=r-1; g=[]; p=h.copy()
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p) and min(g)>=0
    return h,g

# Certify real-rootedness with exact signs between adjacent approximate roots.
def roots(g):
    g=g.copy()
    while g and not g[-1]:g.pop()
    d=len(g)-1
    if d<2:return True,1.
    s=(log(g[0])-log(g[-1]))/d
    co=[exp(log(z)-log(g[0])+j*s) if z else 0 for j,z in enumerate(g)]
    rr=np.roots(co[::-1]); gap=0.
    if all(z.imag==0 and z.real<0 for z in rr):
        rr=sorted(-float(z.real)*exp(s) for z in rr)
        ok=True;gap=min((b-a)/b for a,b in zip(rr,rr[1:]))
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            val=sum(c*n**i*v**(d-i) for i,c in enumerate(g))
            if (-1)**j*val<=0:ok=False;break
        if ok:return True,gap
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,gap

print("U(3,4):",calc(base('U',3,4)))
rng=random.Random(63263)
def geom(d):
    k=rng.choice('UPA')
    v=d+rng.choice([0,1,7,30,1000,10**7]) if k=='U' else rng.choice([2,3,7,31,257])
    return (k,d,v),base(k,d,v)
closest=(1,None)
for i in range(1500):
    d=rng.randint(3,8); e=rng.randint(2,7)
    a,A=geom(d);b,B=geom(e)
    t=rng.randint(3,d+e)
    A=trunc(prod(A,B),t);desc=[a,b,t]
    if rng.random()<.6:
        v=rng.randint(1,6); c,C=geom(v); t2=rng.randint(5,max(5,t+v))
        A=trunc(prod(A,C),t2);desc.extend([c,t2])
    h,g=calc(A);ok,gap=roots(g)
    if not ok:
        print("HIT",desc,h,g);break
    if len(g)>=3 and gap<closest[0]:closest=(gap,(desc,g))
else:print("1500 exact real-root checks passed; closest relative gamma-root gap:",closest)
```
