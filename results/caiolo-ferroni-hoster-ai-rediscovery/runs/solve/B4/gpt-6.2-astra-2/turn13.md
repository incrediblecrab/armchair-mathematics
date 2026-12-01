```python
from math import comb
from functools import lru_cache
import random,time

# A q-cone over a GF(q)-representation consists of the apex and the q
# points above each base point. A chain enters the flats containing the
# apex at just one step. Record its projected ranks on either side.
@lru_cache(None)
def steps(r):
    table=[]
    for s in range(1<<r):
        a=[i for i in range(1,r+1) if s>>(i-1)&1]
        row=[]
        for j in range(len(a)+1):
            ranks=a[:j]+[v-1 for v in a[j:]]
            if j and a[j-1]>r:continue
            u=sum(1<<(i-1) for i in set(ranks) if 0<i<r)
            row.append((u,a[j-1] if j else 0))
        table.append(row)
    return table
def cone(f,q,apex=True):
    r=len(f).bit_length();p=[q**j for j in range(r+1)]
    out=[sum(f[u]*p[j] for u,j in row) for row in steps(r)]
    if not apex:
        for i in range(1,len(out),2):out[i]-=f[i>>1]
    return out
@lru_cache(None)
def uni(r,n):
    f=[1]*(1<<(r-1))
    for s in range(1,len(f)):
        j=s.bit_length();u=s^(1<<(j-1));i=u.bit_length()
        f[s]=f[u]*comb(n-i,j-i)
    return f
@lru_cache(None)
def lin(r):
    L=1<<(r-1)
    w=[[0]*L for _ in range((r-1)//2+1)]
    for t in range(L//2):
        if t&(t>>1):continue
        row=w[t.bit_count()];u=L-1-t;s=u
        while True:
            row[s]+=(-1)**((u-s).bit_count())
            if not s:break
            s=(s-1)&u
    return [[(i,z) for i,z in enumerate(row) if z] for row in w]
def gamma(f):return [sum(f[i]*z for i,z in row) for row in lin(len(f).bit_length())]
rng=random.Random(741)
start=time.monotonic();best=1;N=0; best_valid=1; near=None
for it in range(100000):
    a=rng.choice([2,2,2,3]); q=2**rng.choice([1,2,3,4,6,8,12,16,24,32])
    n=rng.choice([a+1, 4, max(a,q//4), max(a,q//2),q+1,q+3,2*q+1,10*q+1,10**11])
    f=uni(a,n);desc=[("U",a,n)]
    for j in range(rng.randint(1,4)):
        apex=rng.random()<.8
        f=cone(f,q,apex)
        desc.append(("C",q,apex))
    b=rng.randint(2,min(len(f).bit_length(),5))
    f=f[:1<<(b-1)]
    desc.append(("T",b))
    p=rng.choice([2,4,16, max(2,q//2),q,q**2,q**4])
    r=rng.choice([5,6])
    for j in range(r-b):
        apex=rng.random()<.8
        f=cone(f,p,apex)
        desc.append(("C",p,apex))
    A,B,C=gamma(f);D=B*B-4*A*C
    N+=1;s=D/(B*B)
    if s<best:best=s;near=desc,(A,B,C)
    if D<0:
        print("Negative discriminant; representation compatibility requires checking:",desc,(A,B,C),D,flush=True)
        break
    if it%1000==0 and time.monotonic()-start>180:break
print("Tested:",N,"minimum normalized discriminant:",best,"parameters:",near)
```
