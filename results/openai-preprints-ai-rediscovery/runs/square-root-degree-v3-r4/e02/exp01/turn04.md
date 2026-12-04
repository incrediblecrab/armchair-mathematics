```python
from math import comb
from functools import lru_cache

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def H(n,r,j): return sum((-1)**i*C(j,i)*C(n-j,r-i) for i in range(j+1))

# n>=13 implies K<=37, hence the even pair bound is T<=-2 in either case.
# There is some a=2 since all a>=2 and 3n>K. Its star gives B=1-n.
for n in (13,17):
    for K in range(36,35*n//(n-1)+1):
        m=K-2*n
        for u in (-1,1):
            for r in range(n+1):
                b=40*u-2*K-8*u*r
                c=16*u-K-b
                # Excess a_i-2 has total m; sum min(excess_i,excess_j)<=binom(m,2).
                if not -2*C(n,2)-2*C(m,2)<=3*b<=-2*C(n,2): continue
                W=(n-m)*4+m*9
                if W+abs(b)+abs(c)>256: continue
                S=[16*C(n,l)-K*H(n,l,1)-b*H(n,l,3)-c*H(n,l,5) for l in range(n+1)]
                if any(z%32 or not 0<=z<=32*C(n,l) for l,z in enumerate(S)): continue
                S=[z//32 for z in S]
                print("case",n,K,u,r,b,c,"negative shells",S[:1+n//2])
                def row(a,B,e):
                    Q=16*u*e-a-B
                    D=0
                    for l in range(n):
                        v=a*C(n-1,l)+B*H(n-1,l,2)+Q*H(n-1,l,4)
                        if v%16: return ("frac",l,v)
                        D=S[l]-D+v//16
                        if not max(0,S[l+1]-C(n-1,l+1))<=D<=min(S[l+1],C(n-1,l)):
                            return ("bounds",l+1,D)
                    return ("pass",)
                print(" row a=2",[(e,row(2,1-n,e)) for e in (0,1)])
                for a in range(3,m+3):
                    # 2B >= -2(n-1) - 2 * sum_{j≠i} min(excess_i,excess_j)
                    opts=[(B,e) for B in range(1-n-(m-(a-2)),2-n)
                          if not (B+2*a)%4 for e in (0,1) if row(a,B,e)==("pass",)]
                    if opts: print(" row",a,opts)
```
