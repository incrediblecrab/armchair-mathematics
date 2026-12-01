```python
from math import comb
from functools import lru_cache
def aff(q,m):
    p=q**4;l=q**3*(q+1)*(q*q+1);h=q*q*(q*q+1)*(q*q+q+1)
    b=m*q*q*(q*q+1);z=p*comb(m,2)+comb(m,3)
    return (1, p+m,l+p*m+comb(m,2), q*l+2*(p*m+comb(m,2)),h+z,q*q*h+b+3*z,(q*q+q)*h+b*q*q+3*z,q*(q*q+q)*h+2*b*q*q+6*z)
def beta(f):
    b=list(f); k=1
    while k<len(b):
        for i in range(len(b)):
            if i&k:b[i]-=b[i^k]
        k*=2
    return b
def gam(f):
    b=beta(f); d=len(f).bit_length()-1; g=[0]*(d//2+1)
    for s in range(max(1,len(f)//2)):
        if not s&(s<<1):g[s.bit_count()]+=b[~s]
    return g
def disc3(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d
def fprod(f,g,R=None):
    r=len(f).bit_length(); t=len(g).bit_length()
    if R is None:R=r+t
    @lru_cache(None)
    def go(s,ia,ib,a,b):
        if not s:return f[a]*g[b]
        u=s&-s; k=u.bit_length()
        res=0
        for i in range(max(ia,k-t),min(r,k-ib)+1):
            j=k-i
            res+=go(s-u,i,j,(a|(1<<(i-1)) if 0<i<r else a),
                       (b|(1<<(j-1)) if 0<j<t else b))
        return res
    return [go(s,0,0,0,0) for s in range(1<<(R-1))]
def zneg(f,m):
    r=len(f).bit_length()
    return sum(c*comb(m+s.bit_count(),r) for s,c in enumerate(beta(f)))
for q in (3,97,10007):
 for m in (0,1,(q*q+1)//2,q*q+q+1):
    f=aff(q,m)
    g=gam(fprod(f,f));z=[zneg(f,i) for i in range(1,5)]
    print(q,m, [round(i/g[0],4) for i in g],disc3(g)<0,[round(z[i]**2/(z[i-1]*z[i+1]),4) for i in (1,2)])
```

