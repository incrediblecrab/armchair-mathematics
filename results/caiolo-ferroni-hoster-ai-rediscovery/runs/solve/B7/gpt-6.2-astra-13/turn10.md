```python
from math import comb, log, exp
from functools import cache
from collections import Counter
import numpy as np, random, time
random.seed(7310)
# Unpointed and pointed types. A pointed type stores lower flats not
# containing the marked point and proper lower pointed flats containing it.
R=[0];sub=[{}];F=[(1,)];H=[(1,)];tab={():0}
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def key(c):return tuple(sorted((i,m) for i,m in c.items() if m))
def make(c):
    k=key(c)
    if k in tab:return tab[k]
    r=1+max(R[i] for i,m in k);f=[0]*(1+r//2);h=[0]*(1+(r-1)//2)
    for i,m in k:
        d=r-R[i];w=m*(-1)**(d+1)
        for j,b in enumerate(F[i]):
            for l,z in enumerate(Z(d)):f[j+l]+=w*b*z
            for l,z in enumerate(Z(d-1)):h[j+l]+=w*b*z
    idx=len(R);sub.append(dict(k));R.append(r);F.append(tuple(f));H.append(tuple(h));tab[k]=idx
    return idx
@cache
def prod(a,b):
    if not a:return b
    if not b:return a
    if b<a:return prod(b,a)
    c=Counter()
    for i,m in [*sub[a].items(),(a,1)]:
        for j,n in [*sub[b].items(),(b,1)]:
            if (i,j)!=(a,b):c[prod(i,j)]+=n*m
    return make(c)
av=[];inc=[];plain=[];pool={}
def point(A,I):
    k=(key(A),key(I))
    if k in pool:return pool[k]
    c=Counter(A)
    for i,m in I.items():c[plain[i]]+=m
    v=make(c);z=len(plain);plain.append(v);av.append(dict(k[0]));inc.append(dict(k[1]));pool[k]=z
    return z
@cache
def B(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return B(n-1,k-1,q)+q**k*B(n-1,k,q)
@cache
def pg(r,q):
    return point({0 if not j else plain[pg(j,q)]:B(r-1,j,q)*q**j for j in range(r)},
                 {pg(j,q):B(r-1,j-1,q) for j in range(1,r)})
@cache
def U(r,n):
    if r==1:return pg(1,1)
    return point({0 if not j else plain[pg(j,1)]:comb(n-1,j) for j in range(r)},
                 {pg(j,1):comb(n-1,j-1) for j in range(1,r)})
@cache
def join(a,b):
    if a==0:return b
    if b==0:return a
    if b<a:return join(b,a)
    A=Counter();I=Counter()
    for i,m in av[a].items():
        for j,n in av[b].items():A[prod(i,j)]+=m*n
    for i,m in [*inc[a].items(),(a,1)]:
        for j,n in [*inc[b].items(),(b,1)]:
            if (i,j)!=(a,b):I[join(i,j)]+=m*n
    return point(A,I)
def trunc(a,r):
    if r>=R[plain[a]]:return a
    return point({i:m for i,m in av[a].items() if R[i]<r},
                 {i:m for i,m in inc[a].items() if R[plain[i]]<r})
@cache
def delete(a):
    # From the histogram of flats avoiding p, remove repetitions caused
    # by flats spanning p: each avoider is closed before and after deletion;
    # all remaining deletion flats have their closure containing p with p not a coloop.
    c=Counter(av[a])
    for i,m in inc[a].items():
        v,col=delete(i)
        if not col:c[v]+=m
    is_col=any(R[i]==R[plain[a]]-1 and m==1 and
               sum(n for j,n in av[a].items() if R[j]==R[i])==1
               for i,m in av[a].items())
    # Unique avoiding hyperplane need not imply coloop (e.g. rank one);
    # characterize by total rank-one flat count of that hyperplane.
    def size(z):return 1 if R[z]==1 else sum(n for j,n in sub[z].items() if R[j]==1)
    for i,m in av[a].items():
        if size(i)==size(plain[a])-1 and R[i]==R[plain[a]]-1:return i,True
    return make(c),False
def score(g):
    if len(g)<3:return 1.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,);start=time.monotonic();pg(1,1)
for it in range(1800):
    a=0;desc=[]
    for j in range(random.randint(2,6)):
        r=random.randint(2,5);q=random.choice([1,2,8,128,65536,2**32])
        typ=random.choice("pu")
        b=pg(r,q) if typ=='p' else U(r,q+r)
        a=join(a,b);desc.append((typ,r,q))
        n=R[plain[a]]
        if n>=5:
            for k in {min(12,n), min(10,n-1)}:
                t=trunc(a,k)
                for d,z in enumerate((plain[t],delete(t)[0])):
                    s=score(H[z])
                    if s<best[0]:best=s,desc[:],k,d
                    if s<0:print("candidate",it,best,H[z],flush=True);raise SystemExit
            if random.random()<.4 or n>=10:
                k=random.randrange(3,min(9,n));a=trunc(a,k);desc.append(k)
    if len(R)>80000 or time.monotonic()-start>160:break
print("point joins and 2-sums:",it+1,"sequences;",len(R),"types; closest:",best)
```
