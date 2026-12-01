```python
from functools import cache
from math import comb
import numpy as np
@cache
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@cache
def mu(q,a,b,s): # exclusive dimensions a,b, shared s
    return q**(comb(a+s,2)+comb(b+s,2)-comb(s,2))
@cache
def H(q,a,b,s):
    r=a+b+s
    if r==0:return (1,)
    h=[mu(q,a,b,s)]*r
    for A in range(a+1):
        for B in range(b+1):
            for k in range(s+1):
                f=A+B+k
                if f==0 or f>r-2:continue
                c=gb(s,k,q)*gb(a,A,q)*gb(b,B,q)*q**((A+B)*(s-k))*mu(q,a-A,b-B,s-k)
                for i,v in enumerate(H(q,A,B,k)):
                    for j in range(1,r-f):h[i+j]+=c*v
    return tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def bad(h):
    g=gamma(h);n=len(g)-1
    if n<2:return False
    if n==2:return g[1]**2<4*g[0]*g[2]
    s=np.exp((np.log(float(g[0]/g[-1])))/n)
    return max(abs(z.imag) for z in np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1]))>1e-5
for r in range(5,20):
    for s in range(1,r-1):
        for a in range(1,(r-s)//2+1):
            b=r-s-a
            for q in (2,5,17,101,1009):
                h=H(q,a,b,s)
                if bad(h):
                    print('HIT',q,a,b,s, gamma(h),h);raise SystemExit
    print('done',r,flush=True)
```
