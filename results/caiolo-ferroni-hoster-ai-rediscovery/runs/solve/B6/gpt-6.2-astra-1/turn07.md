```python
from math import comb,log,exp,prod
from functools import cache
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if k>n or k<0:return 0
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def cm(r,terms):
    if not r:return (1,), (1,)
    f=[0]*(r+1);h=f.copy()
    for k,m,p in terms:
        s=r-k
        m*=1 if s%2 else -1
        for i,a in enumerate(p):
            x=m*a
            for j in range(i,i+s):f[j]+=x
            h[i+s]+=x
    return tuple(a+b for a,b in zip(f,h)),tuple(f[:-1])
def margin(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    if len(g)==3:
        a,b,c=g
        return (b*b-4*a*c)/(b*b)
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return -sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep
@cache
def boolean(k):
    return cm(k,((i,comb(k,i),boolean(i)[0]) for i in range(k)))
def go(q,p):
    def size(j):
        if j==0:return 0
        if q<0:return (-q)**(j-1)
        return (q**j-1)//(q-1)
    def cnt(v,j):
        if q<0:return 1 if j==0 else (-q)**(v-j)*G(v-1,j-1,-q)
        return G(v,j,q)
    @cache
    def span(j,k):
        if k<j:return 0
        return comb(size(j),k)-sum(cnt(j,i)*span(i,k) for i in range(j))
    @cache
    def bf(u,k):
        if u+k==0:return boolean(0)
        return cm(u+k,((i+j,G(u,i,p)*comb(k,j),bf(i,j)[0]) for i in range(u+1) for j in range(k+1) if i+j<u+k))
    @cache
    def FP(u,v,e,R):
        # rank function min(r_A(X)+|Y|,u+e+r_B(Y)), truncated to R
        def terms():
            for i in range(u+1):
                for k in range(min(size(v),R-1-i)+1):
                    for j in range(min(v,k)+1):
                        if k-j<u+e-i:
                            yield i+k,G(u,i,p)*cnt(v,j)*span(j,k),bf(i,k)[0]
            for j in range(v+1):
                rj=u+e+j
                if size(j)-j>=e and rj<R:
                    yield rj,cnt(v,j),FP(u,j,e,rj)[0]
        return cm(R,terms())
    return lambda u,v,e,R:FP(u,v,e,R)[1]
best={}
for q in [2,-2,3,-3,8,257]:
 for p in [1,2,127]:
    f=go(q,p)
    for r in range(5,13):
     for u in range(min(r,5)):
      for e in range(min(r-u,6)):
       for v in [r-u-e,r-u-e+1,r-u-e+3]:
        sz=(q**v-1)//(q-1) if q>0 else (-q)**(v-1)
        if sz+u<r:continue
        h=f(u,v,e,r);m=margin(h)
        if r not in best or m<best[r][0]:best[r]=float(m),(q,p,u,v,e)
        if m<0:print("candidate",r,q,p,u,v,e,h);raise SystemExit
print(best)
```
