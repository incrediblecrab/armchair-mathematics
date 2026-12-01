```python
from math import comb,prod,log
from functools import cache
import numpy as np, sympy as sp, time
z=sp.Symbol("z")
@cache
def K(d):return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            v=b*c
            for k,a in enumerate(K(R-i)):f[j+k]+=v*a
    return tuple(f)
def setup(q,mode):
    eps=(-1)**((q-1)//2)
    @cache
    def G(n,k):
        if k==0 or n==k:return 1
        return G(n-1,k-1)+q**k*G(n-1,k)
    def sign(n,e):return eps**(n//2)*e
    @cache
    def O(n,e):
        if not n:return 1
        k=n//2
        if n%2:return 2*q**(k*k)*prod(q**(2*i)-1 for i in range(1,k+1))
        return 2*q**(k*(k-1))*(q**k-sign(n,e))*prod(q**(2*i)-1 for i in range(1,k))
    def isotropic(n,e):
        if n<2:return 0
        return (q**(n-1)-1)//(q-1)+(0 if n%2 else sign(n,e)*q**((n-2)//2))
    def spans(n,e,d):
        if n+d==0:return True
        if mode=='zero':return not n or n>=3 or (n==2 and sign(n,e)==1)
        if mode=='square':return n>=2 or (n==1 and e==1)
        if mode=='nonzero':return n>0
        if mode=='zero+square':return n!=1 or e==1
    @cache
    def sub(n,e):
        out=[];I=1
        for w in range(n//2+1):
            m=n-2*w;E=e*eps**w
            if I==0:break
            for a in range(m+1):
                for b in (-1,1):
                    if (not a and b<0) or (a==m and E*b<0):continue
                    mult,rem=divmod(O(m,E),O(a,b)*O(m-a,E*b));assert rem==0
                    out.append((w,a,b,I*mult))
            I=I*isotropic(m,E)*(q-1)//(q**(w+1)-1)
        return out
    @cache
    def row(d,n,e):
        out=[]
        for w,a,b,v in sub(n,e):
            for i in range(d+1):
                h=w+a+i
                if h==d+n or not spans(a,b,w+i):continue
                out.append((h,f(w+i,a,b),v*G(d,i)*q**((d-i)*(w+a))))
        return out
    @cache
    def f(d,n,e):return calc(n+d,row(d,n,e)) if n+d else (1,)
    def h(d,n,e,R):
        rr=[v for v in row(d,n,e) if v[0]<R]
        return calc(R+1,rr+[(R,calc(R,rr),1)])[1:]
    return h
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-7*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
best={};t0=time.time();ct=0
for q in [5,17,257,65537,7,8191]:
    for mode in ('zero','square','nonzero','zero+square'):
        H=setup(q,mode)
        for N in range(5,21):
            for d in range(N-2):
                for e in (-1,1):
                    for R in range(max(5,N-5),N+1):
                        g=H(d,N-d,e,R);v=score(g);ct+=1
                        if v>1:print('FOUND',q,mode,d,N-d,e,R,g);raise SystemExit
                        if R not in best or v>best[R][0]:best[R]=(v,q,mode,d,N-d,e)
            if time.time()-t0>235:break
        if time.time()-t0>235:break
    if time.time()-t0>235:break
print(ct,best)
```

