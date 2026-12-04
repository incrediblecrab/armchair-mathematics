```python
from math import comb, lcm
from fractions import Fraction as F
from collections import Counter

lev=(1,3,5,7)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,s,j):
    return sum((-1)**i*C(j,i)*C(n-j,s-i) for i in range(min(s,j)+1))
def walk(m):
    D={0:m**7}
    for t in range(1,8):
        E=Counter()
        for u,v in D.items():
            E[u+1]+=v*(m-u)//m
            if u: E[u-1]+=v*u//m
        D=E
        if t in lev: yield F(D[1],m**7)
def row(v):
    den=lcm(*(x.denominator for x in v))
    return tuple(int(x*den) for x in v),84*den
def screen(n):
    layers=[tuple(K(n,s,j) for j in lev) for s in range(n//2+1)]
    match=[row([F(j*C(r,j//2),C(n,j-1)) for j in lev])
           for r in range(1,n//2+1)]
    bucket=[row(list(walk(m))) for m in range(1,n)]
    stat=Counter()
    out=[]
    kmax=min(84+84//(n-1),sum(C(n,s)*abs(n-2*s)*32 for s in range(n+1))//2**n)
    for k in range(85,kmax+1):
        for e in [-1,1]:
            for s in range(n+1):
                D=e*s
                for t in range(C(n,2)+1):
                    v=e*((n-1)*s-t)
                    a=(k,4*(v-11*D+35*e)-3*k,-8*(v-9*D+21*e)+3*k,4*(v-7*D+15*e)-k)
                    stat['init']+=1
                    N=[]
                    for d,w in enumerate(layers):
                        h=32*C(n,d)-e*sum(x*y for x,y in zip(a,w))
                        if h%64 or not 0<=h<=64*C(n,d): break
                        N.append(h//64)
                    else:
                        stat['layer']+=1
                        if not all(abs(sum(x*y for x,y in zip(a,w)))<=b for w,b in match): continue
                        stat['match']+=1
                        if not all(abs(sum(x*y for x,y in zip(a,w)))<=b for w,b in bucket): continue
                        stat['bucket']+=1
                        out.append((e,a,tuple(N)))
    return stat,out
for n in [15,11,12,13,14,16,17]:
    stat,prof=screen(n)
    print(n,dict(stat),'samples',prof[:6])
```
