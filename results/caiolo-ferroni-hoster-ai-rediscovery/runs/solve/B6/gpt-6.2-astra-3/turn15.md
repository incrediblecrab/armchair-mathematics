```python
from math import comb, prod, log, exp
from functools import lru_cache as memo
import numpy as np, time
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def hyp(q):return 1 if q%4==1 else -1
@memo(None)
def orth(n,D,q):
    if not n:return 1
    m=n//2
    if n%2:return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))
    return 2*q**(m*(m-1))*(q**m-D*hyp(q)**m)*prod(q**(2*i)-1 for i in range(1,m))
def iso(n,D,q):
    if not n:return 0
    return (q**(n-1)-1)//(q-1)+(0 if n%2 else D*hyp(q)**(n//2)*q**(n//2-1))
@memo(None)
def subs(n,D,q):
    out=[]
    m=1
    for h in range(n//2+1):
        a=n-2*h; E=D*hyp(q)**h
        for b in range(a+1):
            for B in ([1,-1] if b else [1]):
                if b==a and B!=E:continue
                c=m*orth(a,E,q)//(orth(b,B,q)*orth(a-b,E*B,q))
                out.append((h,b,B,c))
        if a<2:break
        m=m*iso(a,E,q)*(q-1)//(q**(h+1)-1)
        if not m:break
    return tuple(out)
def spans(h,b,B,q,mask):
    if not h+b:return True
    if not b:return mask&1
    if (mask&1) and iso(b,B,q)>0:return True
    if b>=2:return mask&6
    return mask & (2 if B==1 else 4)
@memo(None)
def flats(t,n,D,q,mask):
    out={}
    for h,b,B,c in subs(n,D,q):
        for j in range(t+1):
            T=h+j
            if spans(T,b,B,q,mask):
                key=T,b,B
                out[key]=out.get(key,0)+c*G(t,j,q)*q**((t-j)*(h+b))
    return tuple(out.items())
def calc(t,n,D,q,mask,r,aug):
    if r==0:return (1,)
    h=[0]*(r+aug+1)
    for (i,j,B),m in flats(t,n,D,q,mask):
        d=r-i-j
        if d<=0:continue
        c=m*(-1)**(d+1)
        for k,v in enumerate(F(i,j,B,q,mask)):
            h[k]+=c*v;h[k+d+aug]-=c*v
    for i in range(1,len(h)):h[i]+=h[i-1]
    return tuple(h[:-1])
@memo(None)
def F(t,n,D,q,mask):return calc(t,n,D,q,mask,t+n,1)
def go():
    st=time.monotonic();cnt=0;best=(1e10,None)
    for q in [7,13,31,257,65537]:
        for mask in [1,2,3,6]:
            for n in range(2,20):
                for D in [1,-1]:
                    for t in {0,1,2,5}:
                        if not spans(t,n,D,q,mask):continue
                        for r in sorted(set([5,6,n+t,max(5,n+t-3)])):
                            if not 5<=r<=n+t:continue
                            h=calc(t,n,D,q,mask,r,0);g=[]
                            for i in range((r-1)//2+1):
                                g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
                            assert min(g)>0
                            if len(g)==3:
                                gap=g[1]**2/(4*g[0]*g[2])-1;fail=gap<0
                            else:
                                s=(log(g[0])-log(g[-1]))/(len(g)-1)
                                ls=[log(v)+s*j for j,v in enumerate(g)]
                                rr=np.sort_complex(np.roots([exp(z-max(ls)) for z in ls[::-1]]))
                                gap=min(abs(rr[1:]/rr[:-1]-1));fail=max(abs(rr.imag)/abs(rr))>1.e-7
                            par=q,mask,n,D,t,r;cnt+=1
                            if fail:print("candidate",par,h,g);return
                            if gap<best[0]:best=gap,par
            if time.monotonic()-st>170:print(cnt,best);return
    print(cnt,best)
go()
```
