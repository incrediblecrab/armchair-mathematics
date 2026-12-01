```python
from functools import lru_cache as C
from math import comb, log, exp
import random, numpy as np
from collections import Counter
C=C(None)
Z=('B',0)
def B(r): return ('B',r)
def U(r,n): return B(r) if n==r or r<2 else ('U',r,n)
def P(r,q): return B(r) if r<2 else ('P',r,q)
def T(m,t): return Z if not t else m if rk(m)==t else B(1) if t==1 else ('T',t,m)
def D(a,b): return a if rk(b)==0 else b if rk(a)==0 else ('D',rk(a)+rk(b),a,b)
def Q(a,k,q): return a if not k else P(k,q) if not rk(a) else ('Q',rk(a)+k,a,k,q)
def rk(m): return m[1]
@C
def gb(n,k,q):
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def layer(m,i):
    r=rk(m); kind=m[0]
    if i==0:return ((Z,m,1),)
    if i==r:return ((m,Z,1),)
    if kind=='B': return ((B(i),B(r-i),comb(r,i)),)
    if kind=='U':return ((B(i),U(r-i,m[2]-i),comb(m[2],i)),)
    if kind=='P':return ((P(i,m[2]),P(r-i,m[2]),gb(r,i,m[2])),)
    if kind=='T':return tuple((a,T(b,r-i),z) for a,b,z in layer(m[2],i))
    counts=Counter()
    if kind=='D':
        a,b=m[2:]
        for j in range(max(0,i-rk(b)),min(i,rk(a))+1):
            for l,u,z in layer(a,j):
                for v,w,y in layer(b,i-j):
                    counts[D(l,v),D(u,w)]+=z*y
    if kind=='Q':
        a,k,q=m[2:]
        for j in range(max(0,i-k),min(rk(a),i)+1):
            d=i-j; f=gb(k,d,q)*q**((k-d)*j)
            for l,u,z in layer(a,j):
                counts[Q(l,d,q),Q(u,k-d,q)]+=f*z
    return tuple((a,b,z) for (a,b),z in counts.items())
@C
def mu(m):
    r=rk(m); typ=m[0]
    if typ=='Q':
        a,k,q=m[2:]
        return q**(comb(k,2)+k*rk(a))*mu(a)
    if typ=='D': return mu(m[2])*mu(m[3])
    if typ=='U': return comb(m[2]-1,r-1)
    if typ=='B': return 1
    if typ=='P': return m[2]**comb(r,2)
    return sum((-1)**(r-1-i)*sum(z*mu(a) for a,b,z in layer(m,i)) for i in range(r))
@C
def H(m):
    r=rk(m)
    if not r:return (1,)
    h=[0]*(r+1)
    for i in range(r-1):
        for a,b,z in layer(m,i):
            c=z*mu(b)
            for j,v in enumerate(H(a)):
                h[j+1]+=c*v; h[j+r-i]-=c*v
    for j in range(1,r):h[j]+=h[j-1]
    h[0]+=mu(m)
    assert h[:-1]==h[-2::-1]
    return tuple(h[:-1])
def test(m):
    h=H(m); d=rk(m)-1; g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    if len(g)<3:return 1
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/(g[1]**2)
    l=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(v)-log(g[0])+i*l) for i,v in reversed(list(enumerate(g)))])
    if any(z.imag!=0 for z in roots):
        import sympy as s
        if sum(n for _,n in s.Poly.from_list(g[::-1],s.Symbol('x')).intervals())<len(g)-1:
            print("FOUND",m,h,g,flush=True);return -1
    u=sorted(-z.real for z in roots)
    return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
random.seed(43)
best=(2,None)
for iteration in range(5500):
    r=random.randint(2,5); n=random.choice([r,r+1,2*r,40,1200,10**8])
    m=random.choice([U(r,n),P(r,random.choice([2,4,16,256]))])
    for step in range(random.randint(1,4)):
        s=random.randint(1,4)
        q=random.choice([2,4,16,256,2**32])
        typ=random.randrange(5)
        if typ<=1:m=Q(m,s,q)
        else:
            a=random.choice([B(s),P(s,q),U(s,random.choice([s+2,20,500,10**7]))])
            m=D(m,a)
        if rk(m)>10 or typ==4 or random.random()<.30:
            m=T(m,random.randint(min(4,rk(m)),min(10,rk(m))))
    if rk(m)>=5:
        score=test(m)
        if score<best[0]: best=score,m
        if score<0: print("negative discriminant or nonreal:",m,H(m));break
    if iteration%20==0: layer.cache_clear(); H.cache_clear();mu.cache_clear()
print("Iterations:",iteration+1,"best:",best,flush=True)
```
