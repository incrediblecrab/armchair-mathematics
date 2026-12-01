```python
from functools import cache
from collections import Counter
from math import comb
import numpy as np, sympy as sp, time

# Point restrictions of orthogonal spaces over odd prime fields.
# s is the quadratic character of the determinant of the nonsingular quotient.
def types(d): return (-1,1) if d else (1,)
@cache
def hyper(k,d,s,q):
    C=Counter()
    if k:C[k-1,d,s]+=(q**k-1)//(q-1)*q**d
    if not d:return C
    eps=(-1 if q%4==3 else 1)**(d//2)*s
    if d%2:
        zeros=q**(d-1)
        nneg=(zeros-eps*q**(d//2))//2
        npos=(zeros+eps*q**(d//2))//2
    else:
        z=eps*q**(d//2-1); zeros=q**(d-1)+(q-1)*z
        nneg=npos=(q**(d-1)-z)//2
    if zeros>1:C[k+1,d-2,s*(-1 if q%4==3 else 1)]+=(zeros-1)//(q-1)
    if nneg:C[k,d-1,-s]+=nneg
    if npos:C[k,d-1,s]+=npos
    assert sum(C.values())==(q**(k+d)-1)//(q-1)
    return C
@cache
def lower(k,d,s,q):
    out={};lev={(k,d,s):1}
    for t in range(1,k+d+1):
        nxt=Counter()
        for a,v in lev.items():
            for b,w in hyper(*a,q).items():nxt[b]+=v*w
        den=(q**t-1)//(q-1)
        assert all(v%den==0 for v in nxt.values())
        lev={b:v//den for b,v in nxt.items()}
        out.update(lev)
    return out
# Mask selects any combination of zero, square, and nonsquare norm classes.
def spans(k,d,s,q,mask):
    if not d:return bool(mask&1) or not k
    if d==1:return bool(mask&(2 if s==1 else 4))
    if d>=3:return True
    h=hyper(0,d,s,q)
    z=h.get((1,0,1),0)
    # A line perpendicular to a plus norm line has norm character s.
    pos=h.get((0,1,1),0);neg=h.get((0,1,-1),0)
    return ((z if mask&1 else 0)+(pos if mask&2 else 0)+(neg if mask&4 else 0))>=2
@cache
def B(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@cache
def gamma(k,d,s,q,mask,r,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for (a,b,c),m in lower(k,d,s,q).items():
        h=a+b
        if h>=r or not spans(a,b,c,q,mask):continue
        g=gamma(a,b,c,q,mask,h,0)
        t=r-h;m*=(-1)**(t-1)
        for i,v in enumerate(B(t-e)):
            w=m*v
            for j,u in enumerate(g):p[i+j]+=w*u
    return tuple(p)
def check(p):
    z=np.roots([c/p[0] for c in p[::-1]])
    if min(p)>0 and all(abs(t.imag)<1e-8 and t.real<0 for t in z):
        z=sorted(float(t.real) for t in z)
        for i in range(len(z)-1):
            n,b=((z[i]+z[i+1])/2).as_integer_ratio(); a=p[-1]; h=1
            for c in p[-2::-1]:
                h*=b;a=n*a+h*c
            if a*(-1)**(len(z)-i-1)<=0:break
        else:return True
    x=sp.Symbol("x");f=sp.Poly.from_list(list(reversed(p)),gens=x)
    return sum(m*g.count_roots(-sp.oo,0) for g,m in f.sqf_list()[1])==f.degree()
start=time.monotonic();n=0
for D in range(5,37):
    for q in (3,5,11,101,1009):
        for k in sorted(set((0,1,2,D//2,D-3))):
            d=D-k
            for s in types(d):
                for mask in (1,2,3,6):
                    for r in sorted(set((D,max(5,D-1),max(5,D//2)))):
                        p=gamma(k,d,s,q,mask,r,1);n+=1
                        if not check(p):
                            print("FOUND",k,d,s,q,mask,r,p,flush=True)
                            raise SystemExit
        if time.monotonic()-start>160:break
    print("ambient rank",D,"exact checks",n,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>160:break
```
