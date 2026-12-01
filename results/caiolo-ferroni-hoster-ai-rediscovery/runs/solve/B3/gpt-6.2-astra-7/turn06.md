```python
from math import comb, log, exp
from functools import lru_cache as C
from itertools import accumulate
import numpy as np
C=C(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    v=1
    for j in range(1,min(k,n-k)+1):v=v*(q**(n+1-j)-1)//(q**j-1)
    return v
@C
def span(e,i,q):
    if i<e:return 0
    return comb(gb(e,1,q),i)-sum(gb(e,b,q)*span(b,i,q) for b in range(e))
@C
def boo(i):
    if i==0:return (1,)
    return recur(i,1,[(j,comb(i,j),boo(j)) for j in range(i)])
def recur(r,a,rows):
    p=[0]*(r+a+1)
    for i,m,A in rows:
        s=(-1)**(r-i+1)*m
        for j,x in enumerate(A):p[j]+=s*x;p[j+r-i+a]-=s*x
    return tuple(accumulate(p[:-1]))
@C
def calc(d,q,k,r,a):
    rows=[]
    for i in range(r):
        cnt=sum(gb(d,e,q)*span(e,i,q) for e in range(max(0,i-k+1),min(d,i)+1))
        if cnt:rows.append((i,cnt,boo(i)))
        e=i-k
        if 0<=e<d and gb(e,1,q)>=i:
            rows.append((i,gb(d,e,q),calc(e,q,k,i,1) if i else (1,)))
    return recur(r,a,rows)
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
best={}
for d in range(3,14):
    for k in range(9):
        for q in (2,3,7,31,1024,2**30):
            for r in range(max(5,d+k-4),min(d+k,gb(d,1,q))+1):
                g=gamma(calc(d,q,k,r,0))
                s=score(g)
                if r not in best or s<best[r][0]:best[r]=(round(s,6),d,q,k,r)
                if s<0:print("candidate",d,q,k,r,g,flush=True);raise SystemExit
print(best)
```
