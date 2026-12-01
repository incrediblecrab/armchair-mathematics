```python
from math import comb, log, exp
from functools import lru_cache as cache
import numpy as np
@cache(None)
def S(n,k):
    if n==0:return int(k==0)
    if k<=0 or k>n:return 0
    return S(n-1,k-1)+k*S(n-1,k)
@cache(None)
def W(n,k,q):
    return sum(comb(n,j)*S(j,k)*q**(j-k) for j in range(k,n+1))
def H(r,children):
    # F^{-1} H = (zeta^rev)^sgn. Isolate the diagonal on the left.
    h=[0]*(r+1);h[r]=(-1)**r
    for d,c,p in children:
        for i,v in enumerate(p):
            for t in range(d+1):h[i+t]-=(-1)**d*c*v
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(h[:-1])
@cache(None)
def fam(kind,n,r,q):
    if r==0:return (1,)
    ch=[(r,1,(1,))]
    for d in range(1,r):
        if kind=='D':ls=[(W(n,n-d,q),'D',n-d)]
        elif kind=='part':ls=[(S(n+1,n+1-d),'part',n-d)]
        elif kind=='U':ls=[(comb(n,d),'U',n-d)]
        elif kind=='tip':ls=[(comb(n,d)*q**d,'tip',n-d),(comb(n,d-1),'U',n-d+1)]
        for c,k,m in ls:ch.append((d,c,fam(k,m,r-d,q)))
    return H(r,ch)
def gam(h):
    g=[]
    for i in range((len(h)+1)//2):g.append(h[i]-sum(a*comb(len(h)-1-2*j,i-j) for j,a in enumerate(g)))
    return g
def score(g):
    v=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(a)-log(g[0])+i*v) for i,a in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots):return max(abs(x.imag/x) for x in roots)
    roots=sorted(roots.real)
    return -min(1-y/x for x,y in zip(roots,roots[1:]))
best={}
for kind in ['D','tip','part']:
    for r in list(range(5,16))+[20,25,30,35]:
        for n in (r,r+1,r+5,2*r):
            for q in ([1] if kind=='part' else [2,11,101,10007]):
                h=fam(kind,n,r,q);g=gam(h);s=score(g)
                if s>0:
                    import sympy as sy
                    p=sy.Poly.from_list(g[::-1],sy.Symbol('x')); sq=p.sqf_part()
                    if sq.count_roots(-sy.oo,0)!=sq.degree():print('HIT',kind,n,r,q,h);quit()
                if kind not in best or s>best[kind][0]:best[kind]=(s,n,r,q)
    print(kind,best[kind],flush=True)
```
