```python
from math import comb,log,exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    k=min(k,n-k)
    if not k:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# A q-matroid on a vector space of q-dimension n. Represent its
# projectivization by the inventory of proper flats with their q-dimensions.
# From a Q-matroid, Q=q^e, take field reduction and then a Higgs lift
# against ordinary GF(q)-rank. Rank(S)=min(dim_q(S),rank_Qmat(S)+k).
def P(r,q):return ('P',r,r,q)
def T(m,t):return m if t==m[1] else ('T',t,m[2],m[3],m)
def L(m,e,k,q):
    r,n=m[1:3]
    assert m[3]==q**e
    return ('L',min(e*n,r+k),e*n,q,m,e,k)
@C
def layer(m,i):
    g,r,n,q=m[:4]
    if i==r:return ((m,1),)
    if g=='P':return ((P(i,q),gb(r,i,q)),)
    if g=='T':return layer(m[4],i)
    a,e,k=m[4:]
    u=[]
    if i>=k:
        for F,z in layer(a,i-k):
            if e*F[2]>=i:u.append((L(F,e,k,q),z))
    s=sum(z*span(F,i,e,q) for j in range(max(0,i-k+1),min(i,a[1])+1)
          for F,z in layer(a,j) if e*F[2]>=i)
    if s:u.append((P(i,q),s))
    return tuple(u)
@C
def span(m,i,e,q):
    if e*m[2]<i or m[1]>i:return 0
    return gb(e*m[2],i,q)-sum(z*span(F,i,e,q) for j in range(m[1])
                       for F,z in layer(m,j) if e*F[2]>=i)
@C
def poly(m):
    r=m[1]
    if not r:return (1,),(1,)
    acc=[0]*(r+2);end=[0]*(r+1)
    for i in range(r):
        d=r-i
        for F,z in layer(m,i):
            c=z*(-1)**(d-1)
            for k,v in enumerate(poly(F)[0]):
                e=c*v;acc[k]+=e;acc[k+d+1]-=e;end[k+d]+=e
    for i in range(1,r+1):acc[i]+=acc[i-1]
    f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
    assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
    return f,h[:-1]
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    a,b,c=g[:3]
    if len(g)==3:return (b*b-4*a*c)/(b*b)
    if len(g)==4:
        d=g[3];return (b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d)/(b*b*c*c)
    k=len(g)-1;scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
rng=random.Random(632);start=time.monotonic();best=(2,None);nt=0
for it in range(50000):
    q=rng.choice([2,3,7,31,257,2**16])
    es=[rng.choice([1,2,2,3,4]) for i in range(rng.randint(1,3))]
    qs=[q]
    for e in es:qs.append(qs[-1]**e)
    a=rng.randint(2,8);m=P(a,qs[-1])
    for i in reversed(range(len(es))):
        if m[1]>3 and rng.random()<.65:m=T(m,rng.randint(2,m[1]-1))
        m=L(m,es[i],rng.randint(1,7),qs[i])
    for r in range(5,min(11,m[1])+1):
        h=poly(T(m,r))[1];s=test(h);nt+=1
        if s<best[0]:best=s,(m,r)
        if s<0:print("FOUND",m,r,h,flush=True);quit()
    if it%100==0:
        poly.cache_clear();span.cache_clear();layer.cache_clear();gb.cache_clear()
        if time.monotonic()-start>200:break
print("Certified real:",nt,"closest:",best)
```
