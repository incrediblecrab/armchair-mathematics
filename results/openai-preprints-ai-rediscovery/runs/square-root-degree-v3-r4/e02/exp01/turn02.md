```python
from math import comb
from functools import lru_cache
from collections import Counter

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def H(n,r,j):
    return sum((-1)**i*C(j,i)*C(n-j,r-i) for i in range(j+1))
def parts(n,k,m):
    if n==0:
        if k==0: yield ()
        return
    for i in range(m,k//n+1):
        for p in parts(n-1,k-i,i): yield (i,)+p
def search(n,K,u,r,ps):
    d=K-35
    b=40*u-2*K-8*u*r
    c=16*u-K-b
    if 6*b > -d*n*(n-1): return []
    S=[]
    for l in range(n+1):
        z=16*C(n,l)-K*H(n,l,1)-b*H(n,l,3)-c*H(n,l,5)
        if z%32 or not 0<=z<=32*C(n,l): return []
        S.append(z//32)

    @lru_cache(None)
    def row(a,B,e):
        Q=16*u*e-a-B
        z=0
        total=0
        for l in range(n):
            num=a*C(n-1,l)+B*H(n-1,l,2)+Q*H(n-1,l,4)
            if num%16: return None
            v=num//16
            total+=abs(v)
            z=S[l]-z+v
            if not max(0,S[l+1]-C(n-1,l+1))<=z<=min(S[l+1],C(n-1,l)):
                return None
        return max((256*total+(1<<(n-1))-1)//(1<<(n-1)),a*a+abs(B)+abs(Q),16*a)

    out=[]
    for p in ps:
        W=sum(x*x for x in p)
        if W+abs(b)+abs(c)>256: continue
        if 3*b < sum(d-2*min(x,y) for i,x in enumerate(p) for y in p[i+1:]): continue
        cap=1280-4*W-2*abs(b)
        options={}
        for a in set(p):
            lo=d*(n-1)-2*(sum(min(a,y) for y in p)-a)
            hi=-d*(n-1)
            opt=[]
            for B in range(-((-lo)//2),hi//2+1):
                if (B+2*a)%4: continue
                for e in (0,1):
                    cost=row(a,B,e)
                    if cost is not None: opt.append((B,e,cost))
            if not opt: break
            options[a]=opt
        else:
            dp={(0,0):0}
            for a in sorted(p,key=lambda a:len(options[a])):
                nd={}
                for (s,t),v in dp.items():
                    for B,e,cost in options[a]:
                        k=(s+B,t+e)
                        if k[0]<3*b or k[1]>r or v+cost>cap: continue
                        if v+cost<nd.get(k,cap+1): nd[k]=v+cost
                dp=nd
                if not dp: break
            if (3*b,r) in dp: out.append((p,dp[3*b,r],cap))
    return out

R={}
for n in range(13,37):
    for K in range(36,35*n//(n-1)+1):
        ps=list(parts(n,K,K-35))
        for u in (-1,1):
            for r in range(n+1):
                hits=search(n,K,u,r,ps)
                if hits: R[n,K,u,r]=hits
    rec=[(u,r,len(v)) for (m,K,u,r),v in R.items() if m==n]
    if rec: print(n,rec)
print("total",sum(map(len,R.values())))
```
