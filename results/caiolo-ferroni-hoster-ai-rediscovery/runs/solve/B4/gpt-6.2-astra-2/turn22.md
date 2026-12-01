```python
from math import comb,log,exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    k=min(k,n-k);v=1
    for j in range(1,k+1):v=v*(q**(n-j+1)-1)//(q**j-1) if False else v
    if not k:return 1
    if q==1:return comb(n,k)
    from math import prod
    return prod(q**(n-j)-1 for j in range(k))//prod(q**(j+1)-1 for j in range(k))
@C
def truncated(n,r,q):
    # Proper flags of a rank-r truncation of PG(n-1,q).
    f=[1]*(1<<(r-1))
    for S in range(1,len(f)):
        j=S.bit_length();T=S^(1<<(j-1));i=T.bit_length()
        f[S]=f[T]*gb(n-i,j-i,q)
    return tuple(f)
@C
def G(f):
    r=len(f).bit_length();N=len(f);a=list(f)
    for j in range(r-1):
        m=1<<j
        for S in range(m,N):
            if S&m:a[S]-=a[S-m]
    g=[0]*((r+1)//2)
    for T in range(N//2):
        if not T&(T>>1):g[T.bit_count()]+=a[N-1-T]
    return tuple(g)
@C
def model(n,r,q,h):
    # Virtual q-paving flag vector: every rank-(r-1) hyperplane
    # has q-dimension h. Scale it by [h choose r-1]_q.
    f=truncated(n,r,q);N=len(f)//2
    d=gb(h,r-1,q);v=gb(n,r-1,q)
    return G(tuple(d*a for a in f[:N])+tuple(v*a for a in truncated(h,r-1,q))),d

def test(g):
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
rng=random.Random(741);best=(2,None);nt=0;start=time.monotonic()
for it in range(100000):
    r=rng.randint(5,12);n=r+rng.choice([1,2,4,8,13,22]);q=rng.choice([1,2,4,31,257])
    h1=rng.randint(r-1,n-1);h2=rng.randint(r-1,n-1)
    g1,d1=model(n,r,q,h1);g2,d2=model(n,r,q,h2)
    # Normalize by constant coefficient as well to avoid almost always
    # sampling endpoints when the two Mobius numbers differ greatly.
    a,b=rng.choice([(1,0),(1,1),(3,1),(13,1),(q,1),(1,q**r)])
    g=[a*x*g2[0]+b*y*g1[0] for x,y in zip(g1,g2)]
    s=test(g);nt+=1
    if s<best[0]:best=s,(r,n,q,h1,h2,a,b)
    if s<0:print("Incompatible virtual hyperplane profiles:",best,g,flush=True);break
    if it%100==0:
        if model.cache_info().currsize>2500:G.cache_clear();model.cache_clear();truncated.cache_clear()
        if time.monotonic()-start>190:break
print("Profiles checked:",nt,"closest:",best)
```
