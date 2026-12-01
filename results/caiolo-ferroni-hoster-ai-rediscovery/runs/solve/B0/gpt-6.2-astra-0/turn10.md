```python
from math import comb, log, exp
from functools import lru_cache as C
import random,time,numpy as np
@C(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@C(None)
def sub(w,t,q,j):
    if w==j:return ((t,1),)
    return tuple((i,comb(t,i)*sum((-1)**h*comb(t-i,h)*Q(w-i-h,j-i-h,q) for h in range(min(t-i,j-i)+1))) for i in range(min(j,t)+1))
# Retain a t-point arc in W, plus all lifts of points in an n-point arc
# of rank d in V/W (or of a full PG there, indicated by n=-1).
@C(None)
def calc(w,t,d,n,q,R):
    if R==0:return (1,), (1,)
    A=[0]*(R+1);D=[0]*R
    def add(i,c,lower):
        e=R-i; z=c*(-1)**e
        for a,b in enumerate(lower):
            b*=z
            if a+e<R:D[a+e]+=b
            for j in range(e+1):A[a+j]-=b
    for j in range(min(w,R-1)+1):
        for i,m in sub(w,t,q,j):
            # Spanning flats entirely in W
            if i>=j and m:add(j,m,calc(j,i,0,0,q,j)[0])
            if not m:continue
            for k in range(1,min(d,R-j-1)+1):
                nn=-1 if n==-1 else k if k<d else n
                c=(Q(d,k,q) if n==-1 else comb(n,k) if k<d else 1)
                add(j+k,m*c*q**((w-j)*k),calc(j,i,k,nn,q,j+k)[0])
    h=tuple(u+v for u,v in zip(A,D));assert h==h[::-1]
    return tuple(A),h
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
rng=random.Random(67);best=1e6;t0=time.monotonic()
for it in range(4500):
    w=rng.randint(1,8);d=rng.randint(1,8);q=rng.choice([16,256,2**16,2**32])
    t=rng.choice([0,1,w,w+2,q//2,q+1]); n=rng.choice([-1,d,d+1,2*d,q//2,q+1])
    if w==1:t=min(t,1)
    if d==1:n=1
    if w+d<5:continue
    R=rng.randint(max(5,w+d-4),w+d)
    h=calc(w,t,d,n,q,R)[1];g=gamma(h);v=gap(g)
    if v<best:best,rec=v,(w,t,d,n,q,R)
    if v<0 or time.monotonic()-t0>110:break
print("tested",it+1,"minimum gap",best,rec)
```

