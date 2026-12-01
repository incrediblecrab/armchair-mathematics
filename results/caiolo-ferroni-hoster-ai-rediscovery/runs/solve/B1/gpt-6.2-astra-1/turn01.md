```python
from pathlib import Path
src = r'''
from functools import lru_cache as cache
from itertools import combinations, product
from math import comb, factorial
import sympy as sp

def affine(q,m):
    p=q**4
    l=q**3*(q+1)*(q*q+1)
    h=q*q*(q*q+1)*(q*q+q+1)
    b=m*q*q*(q*q+1)
    z=p*comb(m,2)+comb(m,3)
    return (1, p+m,l+p*m+comb(m,2), q*l+2*(p*m+comb(m,2)),
            h+z,q*q*h+b+3*z,(q*q+q)*h+b*q*q+3*z,q*(q*q+q)*h+2*b*q*q+6*z)

def beta(f):
    b=list(f); k=1
    while k<len(b):
        for i in range(len(b)):
            if i&k:b[i]-=b[i^k]
        k*=2
    return b

def gam(f,aug=False):
    r=len(f).bit_length()
    b=beta(f)
    d=r-int(not aug)
    g=[0]*(d//2+1)
    for s in range(len(f)):
        if not (s&(s<<1) or (not aug and s&(len(f)//2))):
            g[s.bit_count()]+=b[len(f)-1-s]
    return g

def polyfrom(g,d):
    v=[0]*(d+1)
    for j,c in enumerate(g):
        for i in range(d-2*j+1):v[i+j]+=c*comb(d-2*j,i)
    return v

def disc3(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d

@cache(None)
def rankseq(S):
    return [i+1 for i in range(S.bit_length()) if S>>i&1]

def fprod(f,g,R=None):
    r=len(f).bit_length(); t=len(g).bit_length()
    if R is None:R=r+t
    @cache(None)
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
'''
Path("matdual.py").write_text(src)
from matdual import *
for q in (3,9,97,10007):
    for m in (0,1,(q*q+1)//2,q*q+q+1):
        f=affine(q,m)
        g=gam(fprod(f,f))
        z=[zneg(f,i) for i in range(1,5)]
        print(q,m, [round(i/g[0],4) for i in g],sp.sign(disc3(g)),[round(z[i]**2/(z[i-1]*z[i+1]),4) for i in (1,2)])
```

