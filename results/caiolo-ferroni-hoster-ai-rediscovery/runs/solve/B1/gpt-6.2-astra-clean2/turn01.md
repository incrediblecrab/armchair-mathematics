```python
from pathlib import Path
src = r'''
from itertools import combinations
from functools import lru_cache
from math import comb
import sympy as sp
x=sp.Symbol("x")
def flag(r,f):
    return [f(tuple(i+1 for i in range(r-1) if m>>i&1)) for m in range(1<<(r-1))]
def gamma(r,a,aug=False):
    b=list(a)
    for i in range(r-1):
        for m in range(1<<(r-1)):
            if m>>i&1: b[m]-=b[m^(1<<i)]
    g=[0]*((r-1+aug)//2+1)
    for m in range(1<<(r-1 if aug else max(0,r-2))):
        if not m&(m<<1):
            g[m.bit_count()]+=b[(len(a)-1)^m]
    return g
def rr(g):
    pol=sp.Poly.from_list(g[::-1],x)
    return sum(f.count_roots(-sp.oo,0)*e for f,e in pol.sqf_list()[1])==pol.degree()
def proj(q,d,n,r,coal=False):
    @lru_cache(None)
    def ga(a,b):
        if b<0 or b>a:return 0
        if b==0:return 1
        return ga(a-1,b-1)+q**b*ga(a-1,b)
    @lru_cache(None)
    def rec(d,n,S):
        if not S:return 1
        s=S[-1]
        return sum(ga(d,a)*comb(n,s-a)*rec(a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
    def f(S):
        v=rec(d,n,S)
        if coal and S and S[-1]==6:
            v+=q**6*comb(n,4)*(rec(3,4,S[:-1])-rec(3,4,S))
        return v
    return flag(r,f)
def affine(q,m,kind='aff'):
    c=comb
    if kind=='aff':
        p=q**4
        l=q**3*(q+1)*(q*q+1)
        h=q**2*(q*q+1)*(q*q+q+1)
        lsize=q;psize=q*q;pl=q*q+q
        b=m*q*q*(q*q+1); u=0
    else:
        p=(q**6-1)//(q-1)
        l=p*(q**5-1)//(q*q-1)
        h=l*(q**4-1)//(q**3-1)
        lsize=q+1;psize=pl=q*q+q+1
        b=q**9;u=m*l-b*pl
    t=p*c(m,2)+c(m,3)
    l2=p*m+c(m,2)
    return [1,p+m,l+l2,lsize*l+2*l2,h+u+t,
            psize*h+b+(lsize+1)*u+3*t,pl*h+psize*b+(lsize+1)*u+3*t,
            lsize*pl*h+2*psize*b+3*lsize*u+6*t]
def prod(r,a,s,b,R=None):
    if R is None:R=r+s
    @lru_cache(None)
    def splits(S,i,j,m,n):
        if not S:return a[m]*b[n]
        t=S[0]
        return sum(splits(S[1:],k,t-k,m|(1<<(k-1) if 0<k<r else 0),n|(1<<(t-k-1) if 0<t-k<s else 0)) for k in range(max(i,t-s),min(r,t-j)+1))
    return flag(R,lambda S:splits(S,0,0,0,0))
'''
Path("dual.py").write_text(src)
from dual import *
for q in (2,3,7,37,97,512,10007):
    for name,r,a in [('C',7,proj(q,6,q**3,7,True)),('uncoal',7,proj(q,6,q**3,7))]:
        g=gamma(r,a)
        print(name,q,rr(g),[float(i/g[0]) for i in g])
    for name,m in [('aff',(q*q+1)//2),('pack',q*q+q+1),('gab',q**3)]:
        a=affine(q,m,'gab' if name=='gab' else 'aff')
        B=prod(4,a,4,a)
        for R,c in [(8,B),(7,B[:64]),(7,prod(8,B,1,[1],7))]:
            g=gamma(R,c)
            print(name,R,q,rr(g),[round(i/g[0],8) for i in g])
```

