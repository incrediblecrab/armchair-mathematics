```python
from math import comb,lcm
from fractions import Fraction as F
from collections import Counter

def C(n,k): return comb(n,k) if 0<=k<=n else 0
lev=(1,3,5,7)
def K(n,s,j):
    return sum((-1)**i*C(j,i)*C(n-j,s-i) for i in range(min(s,j)+1))
def walk(m):
    D={0:1}
    for t in range(1,8):
        E=Counter()
        for u,v in D.items():
            E[u+1]+=v*(m-u)
            if u:E[u-1]+=v*u
        D=E
        if t in lev: yield F(D[1],m**t)
def row(v,bd):
    den=lcm(*(x.denominator for x in v))
    return tuple(int(x*den) for x in v),bd*den
def profile(n,k):
    layers=[tuple(K(n,s,j) for j in lev) for s in range(3,n//2+1)]
    for e in [-1,1]:
        for s in range(n+1):
            D=e*s
            for t in range(C(n,2)+1):
                v=e*((n-1)*s-t)
                p=4*(v-11*D+35*e)-3*k
                q=-8*(v-9*D+21*e)+3*k
                z=32*e-k-p-q
                for d,(a,b,c,h) in enumerate(layers,3):
                    N=32*C(n,d)-e*(a*k+b*p+c*q+h*z)
                    if N%64 or not 0<=N<=64*C(n,d):break
                else:yield (k,p,q,z)
def okay(a,rows):
    return all(abs(sum(x*y for x,y in zip(a,w)))<=b for w,b in rows)
B={0:0}
for n in range(1,24):
    top=sum(C(n,s)*abs(n-2*s)*32 for s in range(n+1))//2**n
    if n<=7:
        B[n]=top
        print(n,top)
        continue
    top=min(top,n*B[n-1]//(n-1))
    M=[row([F(j*C(r,j//2),C(n,j-1)) for j in lev],B[n-r])
       for r in range(1,n//2+1)]
    W=[row(list(walk(m)),B[m]) for m in range(1,n)]
    stat=Counter()
    for k in range(top,B[n-1],-1):
        for a in profile(n,k):
            stat['layer']+=1
            if not okay(a,M):continue
            stat['match']+=1
            if not okay(a,W):continue
            stat['bucket']+=1
        if stat['bucket']:
            B[n]=k
            break
    else:B[n]=B[n-1]
    print(n,'cap',B[n],'top',top,dict(stat),flush=True)
```
