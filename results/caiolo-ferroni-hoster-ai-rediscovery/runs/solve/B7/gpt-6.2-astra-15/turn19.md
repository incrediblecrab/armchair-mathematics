```python
# Iterate generic cones. Over a transcendental extension, lift m parallel
# copies of each column with independent generic heights, and add the apex.
from functools import lru_cache as memo
from math import comb,log
import numpy as np,sympy as sp,random,time
R=18
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def pg(d,q):return ('p',d,q if d>1 else 1)
def cone(A,m):return ('c',A[1]+1,(A,m)) if A[1] else pg(1,1)
def cut(A,d):return ('t',d,A) if d<A[1] else A
@memo(None)
def powc(s,m,k):
    return sum((-1)**(s-j)*comb(s,j)*comb(m*j,k) for j in range(s+1))
@memo(None)
def N(A): # (# k-subsets of rank j), k<=R
    tag,d,p=A
    D={}
    def add(k,j,v):
        if k<=R and v:D[k,j]=D.get((k,j),0)+v
    if tag=='p':
        for k in range(R+1):
            v=[]
            for j in range(min(k,d)+1):
                n=j if p==1 else (p**j-1)//(p-1)
                v.append(comb(n,k)-sum(Q(j,i,p)*s for i,s in enumerate(v)))
                add(k,j,Q(d,j,p)*v[-1])
    if tag=='t':
        for (k,j),v in N(p).items():add(k,min(d,j),v)
    if tag=='c':
        U,m=p
        for (s,j),v in N(U).items():
            for k in range(s,min(R,m*s)+1):
                w=powc(s,m,k)*v
                add(k,min(k,j+1),w);add(k+1,j+1,w)
    return D
@memo(None)
def L(A):
    tag,d,p=A
    if tag=='p':return tuple((pg(j,p),Q(d,j,p)) for j in range(d+1))
    if tag=='t':return tuple((V,v) for V,v in L(p) if V[1]<d)+((A,1),)
    U,m=p
    return (tuple((pg(j,1),v*m**j) for (j,k),v in N(U).items() if j==k)+
            tuple((cone(V,m),v) for V,v in L(U)))
@memo(None)
def FH(A,aug):
    d=A[1]
    if not d:return (1,)
    p=[0]*((d-(not aug))//2+1)
    for V,v in L(A):
        j=d-V[1]
        if not j:continue
        for k,b in enumerate(g(j-(not aug))):
            for l,e in enumerate(FH(V,True)):p[k+l]+=(-1)**(j+1)*v*b*e
    return tuple(p)
rng=random.Random(2772);best=(100,None);start=time.time();tot=0
for it in range(1200):
    A=pg(rng.randint(1,8),rng.choice([1,2,7,31]))
    for _ in range(rng.randint(2,9)):
        m=rng.choice([1,1,2,5,21,1009,100003])
        A=cone(A,m)
        if rng.random()<.14 and A[1]>2:A=cut(A,rng.randint(2,A[1]-1))
    if A[1]<5:continue
    a=FH(A,False);tot+=1;assert min(a)>0
    d=len(a)-1;s=(a[0]/a[-1])**(1/d)
    Rts=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
    if max(abs(x.imag) for x in Rts)>1e-8:
        f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',A,a,f.intervals());break
    Rs=sorted(abs(Rts));sep=min(log(y/x) for x,y in zip(Rs,Rs[1:]))
    if sep<best[0]:best=sep,A
    if it%20==0:L.cache_clear();N.cache_clear();FH.cache_clear()
    if time.time()-start>85:break
print(tot,best,round(time.time()-start,1))
```
