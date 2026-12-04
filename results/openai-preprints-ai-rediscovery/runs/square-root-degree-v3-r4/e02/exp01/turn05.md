```python
from math import comb
from functools import lru_cache
def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def H(n,r,j): return sum((-1)**i*C(j,i)*C(n-j,r-i) for i in range(j+1))
def screen(n,K,u,r):
    h=2*((K-34)//2)
    m=K-h*n
    if m<0: return
    b=40*u-2*K-8*u*r
    c=16*u-K-b
    if not -h*C(n,2)-m*(m-1)<=3*b<=-h*C(n,2): return
    if m<n and (2*h-(n-1)*(h//2))%4: return
    S=[]
    for l in range(n//2+1):
        z=16*C(n,l)-K*H(n,l,1)-b*H(n,l,3)-c*H(n,l,5)
        if z%32 or not 0<=z<=32*C(n,l): return
        S.append(z//32)
    opts=[]
    for a in range(h,h+m+1):
        Bmax=-(h//2)*(n-1)
        for B in range(Bmax-min((n-1)*(a-h),m-(a-h)),Bmax+1):
            if (B+2*a)%4: continue
            for e in (0,1):
                Q=16*u*e-a-B
                D=0
                for l in range(len(S)-1):
                    v=a*C(n-1,l)+B*H(n-1,l,2)+Q*H(n-1,l,4)
                    if v%16: break
                    D=S[l]-D+v//16
                    if not max(0,S[l+1]-C(n-1,l+1))<=D<=min(S[l+1],C(n-1,l)): break
                else: opts.append((a,B,e))
    return (n,K,u,r,b,c,S,opts)
for n in range(5,37):
    for K in range(36,35*n//(n-1)+1):
        for u in (-1,1):
            for r in range(n+1):
                out=screen(n,K,u,r)
                if out:
                    *_,b,c,S,opt=out
                    print((n,K,u,r),S[0:5],opt)
```

