```python
from pathlib import Path
src = r'''
from functools import lru_cache as cache0
from math import comb
from fractions import Fraction
import sympy as sp
cache=cache0(None)
@cache
def gb(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# rank-r truncation of PG(d-1,q) plus n independent points
@cache
def mob(q,d,n,r):
    if r==0: return 1
    return (-1)**(r+1)*sum((-1)**(a+b)*gb(d,a,q)*q**comb(a,2)*comb(n,b) for a in range(min(d,r-1)+1) for b in range(min(n,r-1-a)+1))
@cache
def h(q,d,n,r):
    if not r: return (1,)
    H=[mob(q,d,n,r)]*r
    for a in range(min(d,r-2)+1):
        for b in range(min(n,r-2-a)+1):
            if a+b==0: continue
            c=gb(d,a,q)*comb(n,b)*mob(q,d-a,n-b,r-a-b)
            for i,v in enumerate(h(q,a,b,a+b)):
                for j in range(1,r-a-b):
                    H[i+j]+=c*v
    return tuple(H)
def gamma(h):
    d=len(h)-1
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def bad(h):
    g=gamma(h)
    while len(g)>1 and not g[-1]: g.pop()
    if len(g)<3: return False
    if len(g)==3: return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g[::-1]
        return 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d<0
    import numpy as np
    # scale so endpoint magnitudes agree
    s=(g[0]/g[-1])**(1/(len(g)-1))
    v=np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1])
    return max(abs(z.imag) for z in v)>1e-5
'''
Path('dual_search_lib.py').write_text(src)
exec(src)
for q in (2,5,17,101,512):
    for n in (4,q,min(q**3,4*q),q*q,q**3):
        if not (4<=n<=q**3):continue
        H=[u-q**6*comb(n,4)*v for u,v in zip(h(q,6,n,7),h(q,3,4,7))]
        print('C',q,n,bad(H),[round(x/H[0],5) for x in gamma(H)])
for r in range(5,14):
    found=False
    for q in (2,5,23,101):
        for d in (3,r-1,r,r+2):
            for n in (r, q, q*q, q**3, q**4):
                if r>d+n: continue
                H=h(q,d,n,r)
                if bad(H): 
                    print('hit',q,d,n,r,H);found=True;break
            if found:break
        if found:break
    if found:break
print('done')
```
