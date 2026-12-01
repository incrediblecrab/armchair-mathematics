```python
from math import comb,log,exp,prod
from itertools import accumulate
from functools import lru_cache as C
import numpy as np,random
C=C(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    v=1
    for j in range(1,min(k,n-k)+1):v=v*(q**(n+1-j)-1)//(q**j-1)
    return v
def rec(r,rows,a):
    if r==0:return (1,)
    p=[0]*(r+a+1)
    for i,m,A in rows:
        s=(-1)**(r-i+1)*m
        for j,x in enumerate(A):p[j]+=s*x;p[j+r-i+a]-=s*x
    return tuple(accumulate(p[:-1]))
@C
def pg(d,q):return rec(d,[(i,gb(d,i,q),pg(i,q)) for i in range(d)],1)
def cap(w,d,q,r):
    # w = unsigned Whitney numbers of the restriction outside a full hyperplane
    N=[0]+[sum((-1)**(k-1)*wk*gb(d+1-k,j-k,q) for k,wk in enumerate(w) if 1<=k<=j) for j in range(1,r+1)]
    B=[(1,)]
    for j in range(1,r):
        rows=[(i,N[j]*gb(j-1,i,q),pg(i,q)) for i in range(j)]
        rows.extend((i,gb(d+1-i,j-i,q),B[i]) for i in range(1,j))
        B.append(rec(j,rows,1))
    return rec(r,[(i,gb(d,i,q),pg(i,q)) for i in range(r)]+[(i,1,B[i]) for i in range(1,r)],0)
def gamma(a):
    d=len(a)-1;b=[]
    for i in range(d//2+1):
        b.append(a[i]-sum(b[j]*comb(d-2*j,i-j) for j in range(i)))
    return b
def score(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=np.roots([exp(log(x)-log(g[0])+i*(log(g[0])-log(g[-1]))/(len(g)-1)) for i,x in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1e-8:return -max(abs(x.imag)/abs(x) for x in roots)
    a=sorted(-x.real for x in roots)
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
def polymul(f,g):
    v=[0]*(len(f)+len(g)-1)
    for j,y in enumerate(g):
        for i,x in enumerate(f):v[i+j]+=x*y
    return v
def capw(w,d,q):
    return polymul(prodpoly([q**i for i in range(d)]),[1,w[1]])
def prodpoly(es):
    w=[1]
    for e in es:w=polymul(w,[1,e])
    return w
random.seed(3116);best={}
for it in range(4500):
    d=random.randrange(4,17);e=random.randint(1,d+1)
    q=2**random.choice([1,2,3,4,8,12,16,24,48])
    typ=random.randrange(4)
    if typ==0: # affine geometry over a subfield
        b=random.choice([2**k for k in range(1,q.bit_length()) if (q.bit_length()-1)%k==0])
        w=prodpoly([1]+[b**i-1 for i in range(1,e)]) if e==2 else None
        # char of AG(e-1,b) via counts and truncations of binomial recurrence
        w=[1]+[b**(e-i)*gb(e-1,i-1,b)*prod(b**s-1 for s in range(1,i)) for i in range(1,e+1)]
    elif typ==1: # sample expected Whitney numbers via Bernoulli affine subset? instead independent points
        w=[comb(e,i) for i in range(e+1)]
    elif typ==2:
        n=random.randrange(e,max(e+1,q+1)) if e>=2 and q>=e else e
        w=[comb(n,i) for i in range(e)]+[comb(n-1,e-1)]
    else:
        w=[1]
        while e:
            a=random.randint(1,e);b=random.choice([2**k for k in range(1,q.bit_length()) if (q.bit_length()-1)%k==0])
            w=polymul(w,[1]+[b**(a-i)*gb(a-1,i-1,b)*prod(b**s-1 for s in range(1,i)) for i in range(1,a+1)])
            e-=a
    r=random.randint(5,d+1)
    g=gamma(cap(w,d,q,r));s=score(g)
    if r not in best or s<best[r][0]:best[r]=(round(s,6),d,q,typ)
    if s<0:print("candidate",w,d,q,r,g,flush=True);break
print(best)
```
