```python
from math import comb,log,exp,prod
from functools import lru_cache
import random
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def design(k,n,q):
    T=[[ga(j if j<k else n,i,q) if i<j else 1 for i in range(j+1)] for j in range(k+1)]
    S=[0]+[v[1] for v in T[1:]]
    return T,S
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def calc(k,n,p,l,m,q,r):
    A,_=design(k,n,p); B,S=design(l,m,q)
    def row(d,last,it):
        P=[0]*((d-last)//2+1)
        for t,v,F in it:
            z=d-t
            if z<=0 or not v:continue
            for i,c in enumerate(u(z-last)):
                w=v*c*(1 if z%2 else -1)
                for j,b in enumerate(F):P[i+j]+=w*b
        return P
    L={}
    for i in range(k):
        for j in range(r-i):
            if i==j==0:L[i,j]=[1];continue
            L[i,j]=row(i+j,False,((a+b,A[i][a]*comb(j,b),L[a,b]) for a in range(i+1) for b in range(j+1) if (a,b) in L))
    span=[];upper=[]
    for h in range(l+1):
        if k+h>=r and h<l:break
        span.append([comb(S[h],j)-sum(B[h][a]*span[a][j] for a in range(h)) for j in range(r)])
    if len(span)<l+1:
        for h in range(len(span),l+1):
            span.append([comb(S[h],j)-sum(B[h][a]*span[a][j] for a in range(h)) for j in range(r)])
    for h in [*range(min(r-k,l)),l]:
        d=r if h==l else k+h
        raw=[(i+j,A[k][i]*sum(B[h][b]*span[b][j] for b in range(max(0,j-k+i+1),h+1)),F) for (i,j),F in L.items() if i+j<d]
        raw.extend((k+b,B[h][b],F) for b,F in enumerate(upper))
        upper.append(row(d,h==l,raw))
    return upper[-1]
def margin(P):
    a=[log(c) for c in P];d=len(P)-1;z=[a[i]-a[i+1] for i in range(d)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    T=sorted(set(t+j/32 for t in z for j in range(-160,161)))
    v=[f(t) for t in T]
    return -1 if sum(x*y<0 for x,y in zip(v,v[1:]))<d else 0
rng=random.Random(301);best=(2,None)
for _ in range(5000):
    r=rng.choice([5,6,7,9,11,13]); k=rng.randrange(1,r);l=rng.randrange(r-k,r+1)
    p,q=rng.choices([1,2,4,16,256,65536],k=2);n=k+rng.choice([0,2,6]);m=l+rng.choice([0,2,6])
    par=(k,n,p,l,m,q,r);g=calc(*par);v=margin(g)
    if v<best[0]:best=v,par
    if v<0:print('candidate',best,g);break
print(best)
```
