```python
from math import comb
from functools import lru_cache
import random,time
@lru_cache(None)
def Q(n,k,q):
    if not k or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def pg(r,q):
    return list(range(r+1)),[{j:Q(i,j,q) for j in range(i+1)} for i in range(r+1)]
def un(r,n):
    return list(range(r+1)),[{j:comb(i if i<r else n,j) for j in range(i)}|{i:1} for i in range(r+1)]
def prod(A,B):
    r,D=A;s,E=B;m=len(s)
    return [i+j for i in r for j in s],[{i*m+j:v*w for i,v in d.items() for j,w in e.items()} for d in D for e in E]
def trunc(A,k):
    r,D=A
    if k==r[-1]:return A
    ids=[i for i in range(len(r)) if r[i]<k]+[len(r)-1];idx={v:i for i,v in enumerate(ids)}
    return [r[i] for i in ids[:-1]]+[k],[{idx[t]:v for t,v in D[i].items() if t in idx} for i in ids]
def cone(A,t,q,aff):
    r,D=A;ids=[(k,i) for k in range(t+1) for i in range(len(r)) if not(aff and i==0 and k)]
    ix={a:j for j,a in enumerate(ids)}
    return ([k+r[i] for k,i in ids],
            [{ix[j,h]:Q(k,j,q)*c*q**((k-j)*r[h]) for j in range(k+1)
              for h,c in D[i].items() if (j,h) in ix} for k,i in ids])
def check(A):
    r,D=A;inv=[]
    for i,d in enumerate(D):
        b={i:1}
        for j,c in d.items():
            if j<i:
                for t,v in inv[j].items():b[t]=b.get(t,0)-c*v
        inv.append(b)
    I=[{t:abs(v) for t,v in b.items()} for b in inv];n=r[-1];m=I[-1][0]
    C=[0]*(n+1);T=[[0]*(n+1) for _ in C]
    for j,w in I[-1].items():
        C[r[j]]+=w*I[j][0]
        for k,v in I[j].items():T[r[k]][r[j]]+=w*v*I[k][0]
    return min((C[i]*C[j]/(m*T[i][j]),i,j) for i in range(1,n-2) for j in range(i+2,n-1))
def factor():
    k=random.randint(1,7)
    if random.randrange(2):
        q=random.choice([2,4,8,64,256]);return pg(k,q),('PG',k,q)
    q=k+random.choice([0,5,10000]);return un(k,q),('U',k,q)
random.seed(1923);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<100 and n<15000:
    A,desc=factor()
    for _ in range(4):
        if random.randrange(2):
            B,bd=factor();A=prod(A,B);desc=('product',desc,bd)
        else:
            t=random.randint(1,5);q=random.choice([2,8,256,65536]);f=random.randrange(2)
            A=cone(A,t,q,f);desc=('cone',desc,t,q,f)
        if random.randrange(3)==0 or A[0][-1]>15:
            r=random.randint(min(5,A[0][-1]),min(15,A[0][-1]));A=trunc(A,r);desc=('T',desc,r)
        if A[0][-1]>=5:
            x,i,j=check(A);n+=1
            if x<best[0]:best=x,(desc,i,j)
        if len(A[0])>150:break
print('lowest pairwise ratio',best,n)
```

