```python
from math import comb, exp, log
from functools import lru_cache
import random, time, numpy as np
from sympy import Poly, symbols, oo
x = symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(120000)
def bad(n,s,a,t,q):
    return sum(Q(s,i,q)*Q(n-s,t-i,q)*q**((s-i)*(t-i)) for i in range(a,min(s,t)+1))
def calc(n,s,a,r,q,L):
    rk=list(range(r))+list(range(a,r))+[r]
    rows=[[(t,Q(i,t,q)) for t in range(i)] for i in range(r)]
    for j in range(r-a):
        rows.append([(t,Q(s+j,t,q)-bad(s+j,s,a,t,q)) for t in range(a+j)]+[(r+l,Q(j,l,q)) for l in range(j)])
    rows.append([(t,Q(n,t,q)-L*bad(n,s,a,t,q)) for t in range(r)]+[(r+l,L*Q(n-s,l,q)) for l in range(r-a)])
    assert all(v>=0 for i,v in rows[-1])
    fs=[[1]]
    for i in range(1,len(rk)):
        D=[0]*(rk[i]+2)
        for j,c in rows[i]:
            d=rk[i]-rk[j]; u=(-1)**(1+d)*c
            for k,t in enumerate(fs[j]):
                y=t*u;D[k]+=y;D[k+d+1]-=y
        for k in range(rk[i]):D[k+1]+=D[k]
        fs.append(D[:-1])
    h=fs[-1][:]
    for j,c in rows[-1]:
        for k,t in enumerate(fs[j]):h[k]+=(-1)**(r-rk[j])*c*t
    assert h[0]==0 and h[1:]==h[:0:-1]
    g=[]
    for j in range((r-1)//2+1):
        g.append(h[j+1]-sum(g[k]*comb(r-1-2*k,j-k) for k in range(j)))
    return g
random.seed(177)
best=2; start=time.monotonic(); exact=0
for it in range(30000):
    r=random.randint(5,16);a=random.randint((r+1)//2,r-1);b=2*a-r
    q=random.choice([2,3,7,16,64,256]);s=a+random.choice([1,1,1,2,4,8])
    n=random.randint(2*s-b,2*s+5)
    u=max(s,n-s)*(min(s,n-s)-(s-b)+1)
    L=random.choice([q**u,1,q**random.randrange(u+1),max(1,q**u//2)])
    args=n,s,a,r,q,L; g=calc(*args)
    off=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(t)-log(g[0])+i*off) for i,t in enumerate(g)][::-1])
    z=sorted(abs(y) for y in roots)
    m=min(1-i/j for i,j in zip(z,z[1:]))
    if m<best:best,arg=m,args
    if max(abs(y.imag) for y in roots)>1e-7 or it%200==0:
        p=Poly.from_list(g[::-1],x)
        cnt=sum(f.count_roots(-oo,0)*e for f,e in p.sqf_list()[1]);exact+=1
        if cnt<p.degree():
            print("COUNTEREXAMPLE",args,"gamma",g,"count",cnt);break
    if time.monotonic()-start>160:break
print("searched",it+1,"exact checks",exact,"closest",best,arg)
```
