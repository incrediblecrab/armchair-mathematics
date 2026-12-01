```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np, sympy as sp,time
x=sp.symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n or n<0:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# PG(r-1,q) plus m generic new points on each of k lines through a
# common vertex, in independent directions modulo that vertex.
def compute(r,k,q,m,target):
    @lru_cache(None)
    def pgbool(w,b):
        if not w+b:return (1,)
        lo=((w-i+b-j,Q(w,i,q)*comb(b,j),pgbool(i,j)) for i in range(w+1)
             for j in range(b+1) if i+j<w+b)
        return reduce(w+b,lo,False)
    def reduce(n,lo,top):
        f=[0]*(n+1);h=[0]*(n+1)
        for d,c,F in lo:
            a=c*(-1)**(d+1)
            for i,v in enumerate(F):
                z=a*v;f[i]+=z
                if i+d<n:f[i+d+1]-=z
                if top:h[i+d]-=z
        for i in range(n):f[i+1]+=f[i]
        if top:return tuple(a+b for a,b in zip(f,h))[:-1]
        return tuple(f)
    @lru_cache(None)
    def calc(n,K,R,top):
        D=n-1;lo=[]
        for i in range(min(K,R-1)+1):
            for w in range(min(D-i,R-1-i)+1):
                c=comb(K,i)*m**i*Q(D-i,w,q)*q**((i+1)*w)
                if c:lo.append((R-i-w,c,pgbool(w,i)))
        for w in range(R-1):
            for j in range(min(K,w)+1):
                c=comb(K,j)*sum((-1)**u*comb(K-j,u)*Q(D-j-u,w-j-u,q) for u in range(min(K-j,w-j)+1))
                if c:lo.append((R-1-w,c,calc(w+1,j,w+1,False)))
        return reduce(R,lo,top)
    h=list(calc(r,k,target,True));p=h[:];g=[]
    for j in range((target-1)//2+1):
        a=p[j];g.append(a)
        for i in range(target-2*j):p[i+j]-=a*comb(target-1-2*j,i)
    assert not any(p) and min(g)>0
    return h,g
def test(g):
    d=len(g)-1;z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr)
        ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=sp.Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
print("Fano with/without points added on one line:",compute(3,1,2,1,3),compute(3,1,2,0,3))
rng=random.Random(631874);start=time.monotonic();best=(1,None)
for i in range(4000):
    r=rng.randint(5,16);k=rng.randint(1,r-1);q=rng.choice([2,4,7,31,256,2**16])
    m=rng.choice([1,2,5])*q**rng.randint(0,r-1);target=rng.randint(5,r) if rng.random()<.25 else r
    h,g=compute(r,k,q,m,target);ok,gap=test(g)
    if not ok:print("HIT: r,k,q,m,truncation",r,k,q,m,target,h,g);break
    if gap<best[0]:best=(gap,(r,k,q,m,target))
    if time.monotonic()-start>200:print("time stop",i,best);break
else:print("4000 exact checks for subgeometries with generically thickened pencils passed; closest",best)
```

