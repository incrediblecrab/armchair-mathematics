```python
from math import comb
from functools import lru_cache as C
from itertools import product
import numpy as np, sympy as sp, random, time

@C(None)
def Q(n,k,q):
    if q==1:return comb(n,k)
    a=b=1
    for i in range(min(k,n-k)):
        a*=q**(n-i)-1
        b*=q**(i+1)-1
    return a//b

@C(None)
def weights(d,s):
    return [(-1)**(d-1+i)*comb(d-s-i,i) for i in range((d-s)//2+1)]

def canon(ns,cs):
    # Successive differences of ambient dimensions; absolute rank thresholds.
    out=[]; prev=0
    for n,c in zip(ns,cs):
        if not n:continue
        c=min(c,prev+n)
        out.append([n,c]);prev=c
    # Redundant intermediate constraints.
    j=len(out)-1
    while j>0:
        if out[j-1][1]==out[j][1]:
            out[j][0]+=out[j-1][0];out.pop(j-1)
        elif out[j][1]==out[j-1][1]+out[j][0] and j<len(out)-1:
            out[j+1][0]+=out[j][0];out.pop(j)
        j-=1
    return tuple(n for n,c in out),tuple(c for n,c in out)

@C(None)
def gamma(ns,cs,q):
    r=cs[-1] if cs else 0
    if r==0:return (1,),(1,)
    A=[[0]*(k//2+1) for k in range(r)]
    # Last whole prefix that the flat contains; its complement within
    # the flat is independent over the prefix (rank = c_prefix + tail).
    for p in range(len(ns)):
        cap=cs[p-1] if p else 0
        def visit(j,tail,gap,ways,ws):
            if j==len(ns):
                k=cap+tail
                if k>=r:return
                n,c=canon(ns[:p]+ws,cs)
                for i,v in enumerate(gamma(n,c,q)[1]):A[k][i]+=ways*v
                return
            # For each noncontained prefix the rank candidate must exceed k.
            for w in range(min(ns[j]-(j==p),cs[j]-cap-tail-1)+1):
                visit(j+1,tail+w,gap+ns[j]-w,ways*Q(ns[j],w,q)*q**(gap*w),ws+(w,))
        visit(p,0,0,1,())
    out=[]
    for s in (1,0):
        g=[0]*((r-s)//2+1)
        for k,a in enumerate(A):
            for i,v in enumerate(weights(r-k,s)):
                for j,u in enumerate(a):g[i+j]+=u*v
        out.append(tuple(g))
    return tuple(out)
def quality(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=sorted(np.roots([float(v/g[0]) for v in reversed(g)]),key=abs)
    if max(abs(z.imag)/max(abs(z),1e-100) for z in roots)>1e-4:
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('x'))
        if sum(k for _,k in f.intervals())<f.degree():return -1
    return min((abs(b)-abs(a))/(abs(a)+abs(b)) for a,b in zip(roots,roots[1:]))
random.seed(189);start=time.monotonic();i=0;worst=(1,None)
while i<32000 and time.monotonic()-start<180:
    r=random.randrange(5,12); l=random.randrange(1,min(6,r)+1)
    cs=tuple(sorted(random.sample(range(1,r),l-1)))+(r,)
    ns=tuple(c-d+random.choice([0,1,2,3,6,12,30]) for c,d in zip(cs,(0,)+cs))
    q=random.choice([1,2,3,8,64,1024,2**16])
    args=(*canon(ns,cs),q)
    g=gamma(*args)[0];v=quality(g)
    if v<worst[0]:worst=v,args
    if v<0:
        print("candidate",args,g);break
    i+=1
    if i%500==0:gamma.cache_clear()
print(i,worst)
```
